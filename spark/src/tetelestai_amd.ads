--  Tetelestai's recovery shares, their integrity check (src/tetelestai/shares.js amdEncode and amdDecode,
--  docs/tetelestai.md#recovery-shares), in SPARK (docs/formal.md, section 15). The algebraic manipulation detection
--  (AMD) code of Cramer, Dodis, Fehr, Padró and Wichs (2008) over GF(2^128):
--
--    s = s_1 .. s_d     the secret's length (one byte), the secret, zeros: d 16-byte blocks, d odd
--    t = x^(d+2) + s_1 x + s_2 x^2 + ... + s_d x^d
--    encoding = s || x || t
--
--  What GNATprove shows (scripts/spark.mjs records it in formal/spark/results.json):
--    - no run-time error on any input, of any length: what a stranger types in included;
--    - Amd_Tag computes exactly the AMD code's t above (written plainly in Power and Partial), for every s and x;
--    - Decode_Ok holds exactly when an encoding is well formed (whole blocks, d odd), its t is the one s and x give,
--      compared without stopping at the first difference, and its length byte is 1 .. 16 d - 1;
--    - for every secret of 1 to 255 bytes and every x, decoding what Encode made gives back the secret (Round_Trip).
--
--  What isn't proved here: that a change by anyone holding fewer than k shares is caught except with probability
--  (d + 1)/2^128 (F6.5). That's the AMD code's theorem (a nonzero polynomial of degree d + 1 has at most d + 1 roots),
--  checked exhaustively in GF(2^8) by tests/tetelestai.test.js. What's proved is that this code is that code.

with Interfaces; use Interfaces;
with Tetelestai_Mac; use Tetelestai_Mac;

package Tetelestai_Amd with SPARK_Mode is

   Max_Secret : constant := 255;

   --  d: the 16-byte blocks a secret of Length bytes and its length byte take, made odd (the field's characteristic,
   --  2, mustn't divide d + 2).
   function Blocks_For (Length : Positive) return Positive is
     (if ((Length + 16) / 16) mod 2 = 0 then (Length + 16) / 16 + 1 else (Length + 16) / 16)
   with Pre  => Length <= Max_Secret,
        Post => Blocks_For'Result mod 2 = 1 and Blocks_For'Result * 16 >= Length + 1 and Blocks_For'Result <= 17;

   ---------------------------------------------------------------------------------------------------------------
   --  The AMD code, written the plain way. Ghost: for the prover only.
   ---------------------------------------------------------------------------------------------------------------

   --  X^N.
   function Power (X : Element; N : Natural) return Element is
     (if N = 0 then One else Mul (X, Power (X, N - 1)))
   with Ghost, Subprogram_Variant => (Decreases => N);

   --  Block I of S (I from 1), as a field element.
   function Block_Of (S : Bytes; I : Positive) return Element is
     (From_Bytes (S (S'First + (I - 1) * 16 .. S'First + (I - 1) * 16 + 15)))
   with Pre => S'Last < Natural'Last and then S'Length mod 16 = 0 and then I <= S'Length / 16;

   --  s_1 x + s_2 x^2 + ... + s_N x^N.
   function Partial (S : Bytes; X : Element; N : Natural) return Element is
     (if N = 0 then Zero else Add (Partial (S, X, N - 1), Mul (Block_Of (S, N), Power (X, N))))
   with Ghost,
        Pre => S'Last < Natural'Last and then S'Length mod 16 = 0 and then N <= S'Length / 16,
        Subprogram_Variant => (Decreases => N);

   ---------------------------------------------------------------------------------------------------------------
   --  The code.
   ---------------------------------------------------------------------------------------------------------------

   --  t for s (whole blocks, at least one) and x.
   function Amd_Tag (S : Bytes; X : Element) return Element with
     Pre  => S'Last < Natural'Last and then S'Length mod 16 = 0 and then S'Length >= 16,
     Post => Amd_Tag'Result = Add (Power (X, S'Length / 16 + 2), Partial (S, X, S'Length / 16));

   --  An encoding's d, if it's whole blocks: its blocks less x and t.
   function Well_Formed (E : Bytes) return Boolean is
     (E'Length mod 16 = 0 and then E'Length / 16 >= 3 and then (E'Length / 16 - 2) mod 2 = 1)
   with Pre => E'Last < Natural'Last;

   --  Its parts: s (d blocks), x, t.
   function S_Of (E : Bytes) return Bytes is (E (E'First .. E'Last - 32))
   with Pre => E'Last < Natural'Last and then Well_Formed (E);
   function X_Of (E : Bytes) return Element is (From_Bytes (E (E'Last - 31 .. E'Last - 16)))
   with Pre => E'Last < Natural'Last and then Well_Formed (E);
   function T_Of (E : Bytes) return Block is (E (E'Last - 15 .. E'Last))
   with Pre => E'Last < Natural'Last and then Well_Formed (E);

   --  Whether E's t is the one its s and x give, compared without stopping at the first difference.
   function Tag_Matches (E : Bytes) return Boolean with
     Pre  => E'Last < Natural'Last and then Well_Formed (E),
     Post => Tag_Matches'Result = (To_Bytes (Amd_Tag (S_Of (E), X_Of (E))) = T_Of (E));

   --  Whether E puts back a secret: well formed, its t right, its length byte 1 .. 16 d - 1.
   function Decode_Ok (E : Bytes) return Boolean is
     (Well_Formed (E) and then Tag_Matches (E)
        and then E (E'First) >= 1 and then Natural (E (E'First)) <= E'Length - 32 - 1)
   with Pre => E'Last < Natural'Last;

   --  The secret it puts back: the length byte's count of bytes after it.
   function Decoded (E : Bytes) return Bytes is (E (E'First + 1 .. E'First + Natural (E (E'First))))
   with Pre => E'Last < Natural'Last and then Decode_Ok (E);

   --  s || x || t for a secret of 1 to 255 bytes and x.
   function Encode (Secret : Bytes; X : Block) return Bytes with
     Pre  => Secret'Last < Natural'Last and then Secret'Length in 1 .. Max_Secret,
     Post => Encode'Result'First = 0
               and then Encode'Result'Length = (Blocks_For (Secret'Length) + 2) * 16
               and then Encode'Result (0) = Unsigned_8 (Secret'Length)
               and then (for all I in 1 .. Secret'Length => Encode'Result (I) = Secret (Secret'First + I - 1))
               and then (for all I in Secret'Length + 1 .. Blocks_For (Secret'Length) * 16 - 1 =>
                           Encode'Result (I) = 0)
               and then Encode'Result (Blocks_For (Secret'Length) * 16 .. Blocks_For (Secret'Length) * 16 + 15) = X
               and then Decode_Ok (Encode'Result)
               and then Decoded (Encode'Result) = Secret;

end Tetelestai_Amd;
