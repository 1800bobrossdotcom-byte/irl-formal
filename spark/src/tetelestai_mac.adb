package body Tetelestai_Mac with SPARK_Mode is

   ---------------------------------------------------------------------------------------------------------------
   --  Mul is the field's multiplication (docs/formal.md, section 14): its state after N rounds is the definition's
   --  (Product, Times_X_Power, Shift_Down), round by round. The lemmas are for the prover only (Ghost, ignored when
   --  compiled), each a fact about 64-bit words the solvers check for every value.
   ---------------------------------------------------------------------------------------------------------------
   --  Doubling X through a mask is doubling it the plain way.
   procedure Lemma_Double (X : Element) with
     Ghost,
     Post => Element'(Hi => Shift_Left (X.Hi, 1) or Shift_Right (X.Lo, 63),
                      Lo => Shift_Left (X.Lo, 1) xor (16#87# and (0 - Shift_Right (X.Hi, 63)))) = Times_X (X);
   procedure Lemma_Double (X : Element) is null;

   --  Halving what's left of B after N rounds leaves what's left after N + 1.
   procedure Lemma_Halve (B : Element; N : Natural) with
     Ghost,
     Pre  => N < 128,
     Post => Element'(Hi => Shift_Right (Shift_Down (B, N).Hi, 1),
                      Lo => Shift_Right (Shift_Down (B, N).Lo, 1) or Shift_Left (Shift_Down (B, N).Hi, 63))
             = Shift_Down (B, N + 1);
   procedure Lemma_Halve (B : Element; N : Natural) is
      H : constant Unsigned_64 := B.Hi;
      L : constant Unsigned_64 := B.Lo;
   begin
      if N = 0 then
         pragma Assert (Shift_Down (B, 0) = B);
         pragma Assert (Shift_Down (B, 1) = (Hi => Shift_Right (H, 1), Lo => Shift_Right (L, 1) or Shift_Left (H, 63)));
      elsif N < 63 then
         pragma Assert (Shift_Down (B, N) = (Hi => Shift_Right (H, N), Lo => Shift_Right (L, N) or Shift_Left (H, 64 - N)));
         pragma Assert (Shift_Down (B, N + 1) =
                        (Hi => Shift_Right (H, N + 1), Lo => Shift_Right (L, N + 1) or Shift_Left (H, 63 - N)));
         --  The high word: halving B.Hi shifted down N is B.Hi shifted down N + 1.
         pragma Assert (Shift_Right (Shift_Right (H, N), 1) = Shift_Right (H, N + 1));
         --  The low word: B.Lo's bits from N + 1, then B.Hi's bits 0 .. N above them. Bit N of B.Hi comes up from the
         --  high word's halving; the ones below it from the low word's.
         pragma Assert (Shift_Right (Shift_Right (L, N) or Shift_Left (H, 64 - N), 1) =
                        (Shift_Right (L, N + 1) or Shift_Right (Shift_Left (H, 64 - N), 1)));
         pragma Assert ((Shift_Right (Shift_Left (H, 64 - N), 1) or Shift_Left (Shift_Right (H, N), 63)) =
                        Shift_Left (H, 63 - N));
         pragma Assert ((Shift_Right (Shift_Right (L, N) or Shift_Left (H, 64 - N), 1) or Shift_Left (Shift_Right (H, N), 63)) =
                        (Shift_Right (L, N + 1) or Shift_Left (H, 63 - N)));
      elsif N = 63 then
         pragma Assert (Shift_Down (B, 63) = (Hi => Shift_Right (H, 63), Lo => Shift_Right (L, 63) or Shift_Left (H, 1)));
         pragma Assert (Shift_Down (B, 64) = (Hi => 0, Lo => H));
         pragma Assert (Shift_Right (Shift_Right (H, 63), 1) = 0);
         pragma Assert ((Shift_Right (Shift_Right (L, 63) or Shift_Left (H, 1), 1) or Shift_Left (Shift_Right (H, 63), 63)) = H);
      else
         pragma Assert (Shift_Down (B, N) = (Hi => 0, Lo => Shift_Right (H, N - 64)));
         pragma Assert (Shift_Down (B, N + 1) = (Hi => 0, Lo => Shift_Right (H, N - 63)));
         pragma Assert ((Shift_Right (Shift_Right (H, N - 64), 1) or Shift_Left (0, 63)) = Shift_Right (H, N - 63));
      end if;
   end Lemma_Halve;

   --  Its lowest bit is bit N of B.
   procedure Lemma_Low_Bit (B : Element; N : Natural) with
     Ghost,
     Pre  => N < 128,
     Post => ((Shift_Down (B, N).Lo and 1) = 1) = Bit (B, N);
   procedure Lemma_Low_Bit (B : Element; N : Natural) is null;

   --  Adding X through the mask of Y's lowest bit adds X exactly when that bit is set.
   procedure Lemma_Masked_Add (P, X, Y : Element) with
     Ghost,
     Post => Element'(Hi => P.Hi xor (X.Hi and (0 - (Y.Lo and 1))), Lo => P.Lo xor (X.Lo and (0 - (Y.Lo and 1))))
             = Add (P, (if (Y.Lo and 1) = 1 then X else Zero));
   procedure Lemma_Masked_Add (P, X, Y : Element) is null;

   --  One round: from the state after N rounds to the state after N + 1.
   procedure Lemma_Round (A, B : Element; N : Natural) with
     Ghost,
     Pre  => N < 128,
     Post => Step ((P => Product (A, B, N), X => Times_X_Power (A, N), Y => Shift_Down (B, N))) =
             (P => Product (A, B, N + 1), X => Times_X_Power (A, N + 1), Y => Shift_Down (B, N + 1));
   procedure Lemma_Round (A, B : Element; N : Natural) is
   begin
      Lemma_Double (Times_X_Power (A, N));
      Lemma_Halve (B, N);
      Lemma_Low_Bit (B, N);
      Lemma_Masked_Add (Product (A, B, N), Times_X_Power (A, N), Shift_Down (B, N));
   end Lemma_Round;

   ---------
   -- Mul --
   ---------

   --  Shift and add, 128 rounds whatever B is (Step): each round adds X where B's lowest bit is set, halves B, and
   --  doubles X, reducing by x^128 = x^7 + x^2 + x + 1 when a bit falls off the top, all through masks.
   function Mul (A, B : Element) return Element is
      S : State := (P => Zero, X => A, Y => B);
   begin
      pragma Assert (S = (P => Product (A, B, 0), X => Times_X_Power (A, 0), Y => Shift_Down (B, 0)));
      for I in 0 .. 127 loop
         Lemma_Round (A, B, I);
         S := Step (S);
         pragma Loop_Invariant (S = (P => Product (A, B, I + 1), X => Times_X_Power (A, I + 1), Y => Shift_Down (B, I + 1)));
         pragma Loop_Invariant (if B = Zero then S.P = Zero);
         pragma Loop_Invariant (if B = One then S.P = A);
      end loop;
      return S.P;
   end Mul;

   procedure Lemma_Bytes_Round_Trip (B : Block) is null;
   procedure Lemma_Element_Round_Trip (E : Element) is null;

   --------------
   -- Mac_Once --
   --------------

   function Mac_Once (K : Key; Message : Bytes) return Tag is
      Kk   : constant Element := From_Bytes (K (0 .. 15));
      R    : constant Element := From_Bytes (K (16 .. 31));
      Len  : constant Natural := Message'Length;
      Full : constant Natural := Len / 16;
      Rest : constant Natural := Len mod 16;
      H    : Element := Zero;
      Blk  : Block;
   begin
      pragma Assert (Full * 16 + Rest = Len);
      --  The whole blocks.
      for I in 0 .. Full - 1 loop
         pragma Loop_Invariant (H = Hash_Of (Kk, Message, I));
         Blk := Message (Message'First + I * 16 .. Message'First + I * 16 + 15);
         pragma Assert (for all J in 0 .. 15 => Blk (J) = Message (Message'First + I * 16 + J));
         pragma Assert (From_Bytes (Blk) = Data_Block (Message, I));
         H := Mul (Add (H, From_Bytes (Blk)), Kk);
      end loop;
      pragma Assert (H = Hash_Of (Kk, Message, Full));
      --  The last, zero-padded.
      if Rest > 0 then
         Blk := [others => 0];
         for J in 0 .. Rest - 1 loop
            pragma Loop_Invariant (for all J2 in 0 .. J - 1 => Blk (J2) = Message (Message'First + Full * 16 + J2));
            pragma Loop_Invariant (for all J2 in J .. 15 => Blk (J2) = 0);
            Blk (J) := Message (Message'First + Full * 16 + J);
         end loop;
         pragma Assert (for all J in 0 .. 15 =>
                          Blk (J) = (if Full * 16 + J < Len then Message (Message'First + Full * 16 + J) else 0));
         pragma Assert
           (Blk = [for J in 0 .. 15 =>
                     (if Long_Long_Integer (Full) * 16 + Long_Long_Integer (J) < Long_Long_Integer (Message'Length)
                      then Message (Message'First + Full * 16 + J) else 0)]);
         pragma Assert (From_Bytes (Blk) = Data_Block (Message, Full));
         pragma Assert (Data_Blocks (Len) = Full + 1);
         pragma Assert (Hash_Of (Kk, Message, Full + 1) = Mul (Add (Hash_Of (Kk, Message, Full), Data_Block (Message, Full)), Kk));
         H := Mul (Add (H, From_Bytes (Blk)), Kk);
         pragma Assert (H = Hash_Of (Kk, Message, Full + 1));
      end if;
      pragma Assert (H = Hash_Of (Kk, Message, Data_Blocks (Len)));
      --  The length block, then the pad.
      H := Mul (Add (H, (Hi => 0, Lo => Unsigned_64 (Len))), Kk);
      return To_Bytes (Add (H, R));
   end Mac_Once;

   -----------------
   -- Verify_Once --
   -----------------

   function Verify_Once (K : Key; Message : Bytes; T : Bytes) return Boolean is
      Expected : constant Tag := Mac_Once (K, Message);
      Diff     : Unsigned_8 := 0;
   begin
      if T'Length /= 16 then
         return False;
      end if;
      for I in 0 .. 15 loop
         Diff := Diff or (T (T'First + I) xor Expected (I));
         pragma Loop_Invariant ((Diff = 0) = (for all J in 0 .. I => T (T'First + J) = Expected (J)));
      end loop;
      return Diff = 0;
   end Verify_Once;

end Tetelestai_Mac;
