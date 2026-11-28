--  The proved MAC and AMD check as a small program, for scripts/spark.mjs to run beside src/tetelestai/mac.js and
--  src/tetelestai/shares.js on the same inputs.
--  One request a line on standard input, one answer a line on standard output, all in lowercase hex:
--    T <key, 64 hex> <message, hex, may be empty>             ->  the tag (32 hex)
--    V <key, 64 hex> <message, hex> <tag, hex>               ->  1 or 0
--    M <a, 32 hex> <b, 32 hex>                               ->  a times b in GF(2^128) (32 hex)
--    E <secret, 1 to 255 bytes in hex> <x, 32 hex>            ->  the AMD encoding s || x || t (hex)
--    D <encoding, hex, may be empty>                          ->  1 and the secret (hex), or 0
--  Not itself proved: it only reads and writes text; the arithmetic it calls is.

with Ada.Text_IO; use Ada.Text_IO;
with Interfaces; use Interfaces;
with Tetelestai_Mac; use Tetelestai_Mac;
with Tetelestai_Amd; use Tetelestai_Amd;

procedure Mac_Cli is
   Line : String (1 .. 70_000);
   Last : Natural;

   function Nibble (C : Character) return Unsigned_8 is
     (case C is
         when '0' .. '9' => Character'Pos (C) - Character'Pos ('0'),
         when 'a' .. 'f' => Character'Pos (C) - Character'Pos ('a') + 10,
         when others => raise Constraint_Error with "not hex");

   function Hex (S : String) return Bytes is
      Out_Bytes : Bytes (0 .. S'Length / 2 - 1);
   begin
      for I in Out_Bytes'Range loop
         Out_Bytes (I) := Nibble (S (S'First + 2 * I)) * 16 + Nibble (S (S'First + 2 * I + 1));
      end loop;
      return Out_Bytes;
   end Hex;

   Digits_Of : constant String := "0123456789abcdef";
   procedure Put_Hex (B : Bytes) is
   begin
      for X of B loop
         Put (Digits_Of (Natural (X / 16) + 1));
         Put (Digits_Of (Natural (X mod 16) + 1));
      end loop;
      New_Line;
   end Put_Hex;

   --  The fields of a request: Line (Line'First .. Last) split at single spaces.
   type Span is record
      From, To : Natural;
   end record;
   Fields : array (1 .. 4) of Span;
   Count  : Natural;
begin
   while not End_Of_File loop
      Get_Line (Line, Last);
      Count := 0;
      declare
         Start : Natural := 1;
      begin
         for I in 1 .. Last + 1 loop
            if I = Last + 1 or else Line (I) = ' ' then
               Count := Count + 1;
               Fields (Count) := (Start, I - 1);
               Start := I + 1;
            end if;
         end loop;
      end;
      declare
         function Field (N : Positive) return String is
           (if N <= Count then Line (Fields (N).From .. Fields (N).To) else "");
      begin
         case Line (1) is
            when 'T' =>
               Put_Hex (Mac_Once (Hex (Field (2)), Hex (Field (3))));
            when 'V' =>
               Put_Line (if Verify_Once (Hex (Field (2)), Hex (Field (3)), Hex (Field (4))) then "1" else "0");
            when 'M' =>
               Put_Hex (To_Bytes (Mul (From_Bytes (Hex (Field (2))), From_Bytes (Hex (Field (3))))));
            when 'E' =>
               Put_Hex (Encode (Hex (Field (2)), Hex (Field (3))));
            when 'D' =>
               declare
                  E : constant Bytes := Hex (Field (2));
               begin
                  if Decode_Ok (E) then
                     Put ("1 ");
                     Put_Hex (Decoded (E));
                  else
                     Put_Line ("0");
                  end if;
               end;
            when others =>
               Put_Line ("?");
         end case;
      end;
   end loop;
end Mac_Cli;
