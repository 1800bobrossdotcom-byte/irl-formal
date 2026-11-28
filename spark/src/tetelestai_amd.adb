package body Tetelestai_Amd with SPARK_Mode is

   -------------
   -- Amd_Tag --
   -------------

   --  x, x^2, ... carried along: one multiplication a block for the power, one for the term, then x^(d+2) at the end.
   function Amd_Tag (S : Bytes; X : Element) return Element is
      D : constant Positive := S'Length / 16;
      T : Element := Zero;
      P : Element := One;
   begin
      pragma Assert (P = Power (X, 0) and T = Partial (S, X, 0));
      for I in 1 .. D loop
         P := Mul (X, P);
         T := Add (T, Mul (Block_Of (S, I), P));
         pragma Loop_Invariant (P = Power (X, I) and T = Partial (S, X, I));
      end loop;
      P := Mul (X, Mul (X, P));
      pragma Assert (P = Power (X, D + 2));
      return Add (P, T);
   end Amd_Tag;

   -----------------
   -- Tag_Matches --
   -----------------

   function Tag_Matches (E : Bytes) return Boolean is
      Expected : constant Block := To_Bytes (Amd_Tag (S_Of (E), X_Of (E)));
      Got      : constant Block := T_Of (E);
      Diff     : Unsigned_8 := 0;
   begin
      for I in 0 .. 15 loop
         Diff := Diff or (Got (I) xor Expected (I));
         pragma Loop_Invariant ((Diff = 0) = (for all J in 0 .. I => Got (J) = Expected (J)));
      end loop;
      return Diff = 0;
   end Tag_Matches;

   --  The same bytes give the same sum, whichever array holds them (both indexed from 0, the way Encode's are).
   procedure Lemma_Partial_Same (S1, S2 : Bytes; X : Element; N : Natural) with
     Ghost,
     Pre  => S1'First = 0 and then S2'First = 0 and then S1'Last = S2'Last
               and then S1'Last < Natural'Last and then S1'Length mod 16 = 0 and then N <= S1'Length / 16
               and then (for all K in S1'Range => S1 (K) = S2 (K)),
     Post => Partial (S1, X, N) = Partial (S2, X, N),
     Subprogram_Variant => (Decreases => N);

   procedure Lemma_Partial_Same (S1, S2 : Bytes; X : Element; N : Natural) is
   begin
      if N > 0 then
         Lemma_Partial_Same (S1, S2, X, N - 1);
         pragma Assert (N * 16 <= S1'Length);
         pragma Assert (for all J in 0 .. 15 => S1 ((N - 1) * 16 + J) = S2 ((N - 1) * 16 + J));
         pragma Assert (Block_Of (S1, N) = Block_Of (S2, N));
      end if;
   end Lemma_Partial_Same;

   ------------
   -- Encode --
   ------------

   function Encode (Secret : Bytes; X : Block) return Bytes is
      D : constant Positive := Blocks_For (Secret'Length);
      E : Bytes (0 .. (D + 2) * 16 - 1) := [others => 0];
   begin
      E (0) := Unsigned_8 (Secret'Length);
      for I in 1 .. Secret'Length loop
         E (I) := Secret (Secret'First + I - 1);
         pragma Loop_Invariant (E (0) = Unsigned_8 (Secret'Length));
         pragma Loop_Invariant (for all J in 1 .. I => E (J) = Secret (Secret'First + J - 1));
         pragma Loop_Invariant (for all J in I + 1 .. E'Last => E (J) = 0);
      end loop;
      E (D * 16 .. D * 16 + 15) := X;
      declare
         S : constant Bytes := E (0 .. D * 16 - 1);
         T : constant Block := To_Bytes (Amd_Tag (S, From_Bytes (X)));
      begin
         E (D * 16 + 16 .. D * 16 + 31) := T;
         pragma Assert (for all K in 0 .. D * 16 - 1 => S_Of (E) (K) = S (K));
         Lemma_Partial_Same (S_Of (E), S, From_Bytes (X), D);
         pragma Assert (X_Of (E) = From_Bytes (X));
         pragma Assert (T_Of (E) = T);
         pragma Assert (Tag_Matches (E));
      end;
      return E;
   end Encode;

end Tetelestai_Amd;
