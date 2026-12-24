import BtcLean.Impl.ISA.Spend.KeyHashBoundedReads
import Tests.AxiomCommand

/-!
  # Complete bounded P2PKH reads

  The Cartesian product of four empty encodings and one nonempty push
  exercises 25 pairs. The fixtures retain the expected opcode and data
  independently of the reader.

  Checked claims:
  * All 16 empty pairs and both orders of one empty push select the
    right existing proof. The same check covers a nonempty pair.
  * Both 520-byte payloads fit, while either 521-byte payload fails.
  * Malformed suffixes, extra tokens and small integers remain excluded.
-/

namespace Tests.P2pkhBoundedReads

open BtcLean.Script BtcLean.Impl.ISA.Spend

set_option autoImplicit false
set_option maxRecDepth 65536

private abbrev Fixture := List UInt8 × Token

private def fixtures : List Fixture :=
  [([0], ⟨0, []⟩), ([76, 0], ⟨76, []⟩), ([77, 0, 0], ⟨77, []⟩),
    ([78, 0, 0, 0, 0], ⟨78, []⟩), ([1, 42], ⟨1, [42]⟩)]

private def bounded (bytes : List UInt8) (first second : Token) : Bool :=
  @decide (BoundedKeyHashReads bytes first second)
    (by unfold BoundedKeyHashReads Parses; infer_instance)

private def pair (a b : Fixture) : Bool := bounded (a.1 ++ b.1) a.2 b.2

private theorem matrix : (fixtures.all fun a => fixtures.all (pair a)) = true := by
  decide +kernel

private theorem selection {a b : Fixture} (first : a ∈ fixtures) (second : b ∈ fixtures) :
    if b.2.data = [] then ZeroKeyPush (a.1 ++ b.1) a.2 b.2.opcode
    else KeyHashPushes (a.1 ++ b.1) [a.2, b.2] := by
  have good := List.all_eq_true.mp (List.all_eq_true.mp matrix a first) b second
  unfold pair bounded at good
  have reads : BoundedKeyHashReads (a.1 ++ b.1) a.2 b.2 := by
    unfold BoundedKeyHashReads Parses at good ⊢
    exact of_decide_eq_true good
  rcases BoundedKeyHashReads.pair_iff.mp reads with positive | ⟨empty, zero⟩
  · rw [ite_eq_right (List.length_pos_iff.mp positive.keyBounds.1)]
    exact positive
  rw [ite_eq_left empty]
  exact zero

private def push (op : UInt8) (header : List UInt8) (n : Nat) : Fixture :=
  let payload := List.replicate n (42 : UInt8)
  (op :: (header ++ payload), ⟨op, payload⟩)

private theorem widths :
    pair (push 75 [] 75) (push 76 [76] 76) = true ∧
    pair (push 76 [255] 255) (push 77 [0, 1] 256) = true := by
  decide +kernel

private theorem maximum :
    pair (push 78 [8, 2, 0, 0] 520) (push 78 [8, 2, 0, 0] 520) = true ∧
    pair (push 77 [8, 2] 520) ([0], ⟨0, []⟩) = true ∧
    pair ([0], ⟨0, []⟩) (push 77 [8, 2] 520) = true := by
  decide +kernel

private def accepted (bytes : List UInt8) : Bool :=
  match Token.readAll bytes with
  | [a, b] => bounded bytes a b
  | _ => false

private theorem oversized :
    let extra := push 77 [9, 2] 521
    let before := extra.1 ++ [0]
    let after := 0 :: extra.1
    Parses before ∧ Parses after ∧
    Token.readAll before = [extra.2, ⟨0, []⟩] ∧ Token.readAll after = [⟨0, []⟩, extra.2] ∧
    accepted before = false ∧ accepted after = false := by
  unfold Parses
  decide +kernel

private theorem excluded :
    ([[], [0], [0, 0, 0], [1], [0, 76], [0, 77, 0], [0, 78, 0, 0, 0],
      [79, 0], [0, 79], [80, 0], [0, 80], [81, 0], [0, 81], [96, 0], [0, 96]] :
        List (List UInt8)).all
        (fun bytes => !accepted bytes) = true := by
  decide +kernel

private theorem nonPush :
    Token.readAll [79, 0] = [⟨79, []⟩, ⟨0, []⟩] ∧
    Token.readAll [0, 79] = [⟨0, []⟩, ⟨79, []⟩] ∧
    accepted [79, 0] = false ∧ accepted [0, 79] = false := by
  decide +kernel

private theorem trailing :
    Token.readAll [0, 0, 76] = [⟨0, []⟩, ⟨0, []⟩] ∧ accepted [0, 0, 76] = false := by
  decide +kernel

set_option linter.hashCommand false in
#assert_axioms matrix
set_option linter.hashCommand false in
#assert_axioms selection
set_option linter.hashCommand false in
#assert_axioms widths
set_option linter.hashCommand false in
#assert_axioms maximum
set_option linter.hashCommand false in
#assert_axioms oversized
set_option linter.hashCommand false in
#assert_axioms excluded
set_option linter.hashCommand false in
#assert_axioms nonPush
set_option linter.hashCommand false in
#assert_axioms trailing

end Tests.P2pkhBoundedReads
