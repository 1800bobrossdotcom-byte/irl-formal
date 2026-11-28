--  Tetelestai's one-time MAC (src/tetelestai/mac.js, docs/tetelestai.md#one-time-authentication), in SPARK, so a
--  prover can check it rather than tests alone (docs/formal.md#spark-the-one-time-mac-proved). Wegman and Carter's
--  construction over GF(2^128), reduced by x^128 + x^7 + x^2 + x + 1:
--
--    tag = r + b_1 k^L + b_2 k^(L-1) + ... + b_L k        (Horner's rule)
--
--  where b_1 .. b_L are the message's 16-byte blocks, the last zero-padded, then one block holding its length in
--  bytes. Bytes are big-endian: a block's first byte holds the field element's highest bits. The same as mac.js, byte
--  for byte (scripts/spark.mjs runs both on the same inputs). Unlike mac.js it runs in time that doesn't depend on
--  the key or the message's bytes: no branch or index depends on them.
--
--  What GNATprove shows (scripts/spark.mjs records it in formal/spark/results.json):
--    - no run-time error on any input: no index out of range, no overflow, nothing uninitialised;
--    - the contracts below: bytes in and out round-trip, multiplying by zero gives zero and by one gives the
--      element, and Verify_Once answers exactly whether the tag is Mac_Once's, though it compares without stopping
--      early.

with Interfaces; use Interfaces;

package Tetelestai_Mac with SPARK_Mode is

   type Bytes is array (Natural range <>) of Unsigned_8;
   subtype Block is Bytes (0 .. 15);
   subtype Key is Bytes (0 .. 31);   --  k (16 bytes) then r (16 bytes), used for one message only
   subtype Tag is Block;

   --  An element of GF(2^128): its high and low 64 bits.
   type Element is record
      Hi, Lo : Unsigned_64;
   end record;

   Zero : constant Element := (Hi => 0, Lo => 0);
   One  : constant Element := (Hi => 0, Lo => 1);

   --  Addition in a binary field is XOR.
   function Add (A, B : Element) return Element is
     (Hi => A.Hi xor B.Hi, Lo => A.Lo xor B.Lo);

   ---------------------------------------------------------------------------------------------------------------
   --  What Mul is (docs/formal.md, section 14). Written the plain way, as the field is defined, and proved equal to
   --  Mul for every A and B. Ghost: for the prover only. This package is compiled without running its contracts
   --  (irl.gpr): they're proved, and the textbook sum would cost 128 times Mul's own work.
   ---------------------------------------------------------------------------------------------------------------

   --  The element times x: shift up one bit, and if one falls off the top (x^128), add x^7 + x^2 + x + 1, what x^128
   --  is worth in the field.
   function Times_X (A : Element) return Element is
     (Hi => Shift_Left (A.Hi, 1) or Shift_Right (A.Lo, 63),
      Lo => (if (A.Hi and 16#8000_0000_0000_0000#) = 0 then Shift_Left (A.Lo, 1)
             else Shift_Left (A.Lo, 1) xor 16#87#))
   with Ghost;

   --  A times x^N: N doublings.
   function Times_X_Power (A : Element; N : Natural) return Element is
     (if N = 0 then A else Times_X (Times_X_Power (A, N - 1)))
   with Ghost, Subprogram_Variant => (Decreases => N);

   --  Bit I of an element (bit 0 is x^0, bit 127 is x^127).
   function Bit (E : Element; I : Natural) return Boolean is
     (if I < 64 then (Shift_Right (E.Lo, I) and 1) = 1 else (Shift_Right (E.Hi, I - 64) and 1) = 1)
   with Ghost, Pre => I < 128;

   --  The product, by its definition: A times x^I, summed over the bits I of B that are set (the first N of them).
   --  With N = 128 it's A·B reduced by x^128 + x^7 + x^2 + x + 1: the multiplication of GF(2^128).
   function Product (A, B : Element; N : Natural) return Element is
     (if N = 0 then Zero
      else Add (Product (A, B, N - 1), (if Bit (B, N - 1) then Times_X_Power (A, N - 1) else Zero)))
   with Ghost, Pre => N <= 128, Subprogram_Variant => (Decreases => N);

   --  B shifted down N bits (what's left of B after N of Mul's rounds).
   function Shift_Down (B : Element; N : Natural) return Element is
     (if N = 0 then B
      elsif N < 64 then (Hi => Shift_Right (B.Hi, N), Lo => Shift_Right (B.Lo, N) or Shift_Left (B.Hi, 64 - N))
      else (Hi => 0, Lo => Shift_Right (B.Hi, N - 64)))
   with Ghost, Pre => N <= 128;

   --  Mul's working state: the product so far, A times x^i, and what's left of B.
   type State is record
      P, X, Y : Element;
   end record;

   --  One of Mul's 128 rounds, as Mul runs it: add X where Y's lowest bit is set and halve Y (through a mask, not a
   --  branch), and double X, reducing through a mask too. No branch or index depends on A or B.
   function Step (S : State) return State is
     (P => (Hi => S.P.Hi xor (S.X.Hi and (0 - (S.Y.Lo and 1))),
            Lo => S.P.Lo xor (S.X.Lo and (0 - (S.Y.Lo and 1)))),
      X => (Hi => Shift_Left (S.X.Hi, 1) or Shift_Right (S.X.Lo, 63),
            Lo => Shift_Left (S.X.Lo, 1) xor (16#87# and (0 - Shift_Right (S.X.Hi, 63)))),
      Y => (Hi => Shift_Right (S.Y.Hi, 1), Lo => Shift_Right (S.Y.Lo, 1) or Shift_Left (S.Y.Hi, 63)));

   --  Mul is the field's multiplication: for every A and B, its result is the product by definition. And so
   --  multiplying by zero gives zero, and by one the element (as before, now from the definition).
   function Mul (A, B : Element) return Element with
     Post => Mul'Result = Product (A, B, 128)
               and then (if B = Zero then Mul'Result = Zero)
               and then (if B = One then Mul'Result = A);

   --  Big-endian: a block's first byte holds the element's highest bits.
   function From_Bytes (B : Block) return Element is
     (Hi => Shift_Left (Unsigned_64 (B (0)), 56) or
         Shift_Left (Unsigned_64 (B (1)), 48) or
         Shift_Left (Unsigned_64 (B (2)), 40) or
         Shift_Left (Unsigned_64 (B (3)), 32) or
         Shift_Left (Unsigned_64 (B (4)), 24) or
         Shift_Left (Unsigned_64 (B (5)), 16) or
         Shift_Left (Unsigned_64 (B (6)), 8) or
         Unsigned_64 (B (7)),
      Lo => Shift_Left (Unsigned_64 (B (8)), 56) or
         Shift_Left (Unsigned_64 (B (9)), 48) or
         Shift_Left (Unsigned_64 (B (10)), 40) or
         Shift_Left (Unsigned_64 (B (11)), 32) or
         Shift_Left (Unsigned_64 (B (12)), 24) or
         Shift_Left (Unsigned_64 (B (13)), 16) or
         Shift_Left (Unsigned_64 (B (14)), 8) or
         Unsigned_64 (B (15)));

   function To_Bytes (E : Element) return Block is
     [Unsigned_8 (Shift_Right (E.Hi, 56) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Hi, 48) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Hi, 40) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Hi, 32) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Hi, 24) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Hi, 16) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Hi, 8) and 16#FF#),
      Unsigned_8 (E.Hi and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 56) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 48) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 40) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 32) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 24) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 16) and 16#FF#),
      Unsigned_8 (Shift_Right (E.Lo, 8) and 16#FF#),
      Unsigned_8 (E.Lo and 16#FF#)];

   --  The two are each other's inverse (proved from their definitions above).
   procedure Lemma_Bytes_Round_Trip (B : Block) with
     Ghost, Post => To_Bytes (From_Bytes (B)) = B;
   procedure Lemma_Element_Round_Trip (E : Element) with
     Ghost, Post => From_Bytes (To_Bytes (E)) = E;

   --  The 16-byte tag of Message under the one-time key. A message is under 2 GB: its last index below Natural'Last,
   --  so its length is a Natural (the prover found the one array it couldn't measure: 0 .. Natural'Last).
   ---------------------------------------------------------------------------------------------------------------
   --  What Mac_Once computes, written as Lean writes it (formal/lean/Irl/Blocks.lean `blocksOf`, Irl/Mac.lean
   --  `hornerFold`; docs/formal.md, section 23): the message's 16-byte blocks, big-endian, the last zero-padded, then
   --  its length; Horner's rule over them with k from 0; then the pad r added. Ghost: for the prover only.
   ---------------------------------------------------------------------------------------------------------------

   --  How many 16-byte blocks the message's bytes make (the last may be partial).
   function Data_Blocks (Len : Natural) return Natural is (Len / 16 + (if Len mod 16 = 0 then 0 else 1))
   with Ghost;

   --  Block I (from 0): its 16 bytes big-endian, zero past the message's end (Lean's `padBlock`).
   function Data_Block (M : Bytes; I : Natural) return Element is
     (From_Bytes
        ([for J in 0 .. 15 =>
            (if Long_Long_Integer (I) * 16 + Long_Long_Integer (J) < Long_Long_Integer (M'Length)
             then M (M'First + I * 16 + J) else 0)]))
   with Ghost, Pre => M'Last < Natural'Last and then I < Data_Blocks (M'Length);

   --  Horner's rule over the first N blocks, from 0 (Lean's `hornerFold k 0`).
   function Hash_Of (K : Element; M : Bytes; N : Natural) return Element is
     (if N = 0 then Zero else Mul (Add (Hash_Of (K, M, N - 1), Data_Block (M, N - 1)), K))
   with Ghost, Pre => M'Last < Natural'Last and then N <= Data_Blocks (M'Length),
        Subprogram_Variant => (Decreases => N);

   --  The tag by that definition: every block, then the length block, then the pad.
   function Mac_Spec (K : Key; M : Bytes) return Tag is
     (To_Bytes
        (Add (Mul (Add (Hash_Of (From_Bytes (K (0 .. 15)), M, Data_Blocks (M'Length)),
                        (Hi => 0, Lo => Unsigned_64 (M'Length))),
                   From_Bytes (K (0 .. 15))),
              From_Bytes (K (16 .. 31)))))
   with Ghost, Pre => M'Last < Natural'Last;

   --  The 16-byte tag of Message under the one-time key: exactly the definition above, for every key and message.
   function Mac_Once (K : Key; Message : Bytes) return Tag with
     Pre  => Message'Last < Natural'Last,
     Post => Mac_Once'Result = Mac_Spec (K, Message);

   --  Whether T is Message's tag under the one-time key, compared without stopping at the first difference.
   function Verify_Once (K : Key; Message : Bytes; T : Bytes) return Boolean with
     Pre  => Message'Last < Natural'Last,
     Post => Verify_Once'Result =
       (T'Length = 16 and then (for all I in 0 .. 15 => T (T'First + I) = Mac_Once (K, Message) (I)));

end Tetelestai_Mac;
