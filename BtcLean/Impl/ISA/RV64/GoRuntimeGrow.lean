import BtcLean.Impl.ISA.RV64.ArrayMakes
import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.GrowCalls
import BtcLean.Impl.ISA.RV64.TagLookup

/-!
  # The library serves the growth of a bytes.Buffer and the lookup of a tag on RV64

  The code of bytes.Buffer, of the wire writers and of TaggedHash is linked, and
  the example states run it. This code calls the Go runtime. The library of simple
  functions meets the contracts of these calls.

  Checked claims:
  * The library gives an array for an append to a nil slice, makes and clears an
    array, and reports that there is no panic.
  * The lookup of a tag returns the value of the entry with this key.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {depth : Nat}

/-- Equal records are kept records. -/
private theorem kept_same {m : Memory} : Kept A m m := .inl fun _ _ => rfl

/-- The library gives a new array for an append to a nil slice. -/
theorem grown (u : Usable p A) : GrowsBytes p (library A) A.strict depth := by
  intro n I start s e _ size _ _ type _ small _ room
  have count : (s.regs 11).toNat = n := by
    rw [size]
    exact Nat.mod_eq_of_lt (by omega)
  have le : 8 * ((n + 7) / 8) ≤ rounded n := by
    unfold rounded
    omega
  obtain ⟨-, read, write, free, live, -, effect⟩ := take_spec (sp := s.regs 2)
    (rs := [(s.regs 2 + 8, 40)]) u (room _ le) fun i => s.mem (s.regs 10 + word i)
  refine answerTake (x := A.top s.mem) (y := s.regs 11) (z := word (8 * ((n + 7) / 8))) ?_
    (room _ le) ⟨⟨rfl, rfl, rfl⟩, size, _, rfl, by omega, le, ⟨read, write, free, live⟩, effect⟩
  unfold plan
  dsimp only
  rw [e.pc]
  iterate 4 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, ite_eq_left type, count]

/-- The library makes a slice of bytes. -/
theorem made (u : Usable p A) : MakesBytes p (library A) A.strict depth := by
  intro n cap I start s e type _ size _ small _ room
  obtain ⟨-, read, write, free, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u room fun _ => 0
  refine answerTake (plan_slice e.pc ?_) room ⟨⟨rfl, rfl, rfl⟩, ⟨read, write, free, live⟩, effect⟩
  rw [type, size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Nat.one_mul _

/-- The library makes an array of 32 bytes. -/
theorem arrays (u : Usable p A) : ArrayMakes p (library A) A.strict
    (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type) 32 depth := by
  intro I start s e type _ room
  have eq := plan_object (A := A) (n := 32) e.pc (by rw [type]; decide)
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 8)]) u room fun _ => 0
  exact answerTake eq room
    ⟨⟨rfl, rfl, rfl⟩, fun _ => lined, read, write, fresh, live, bytes, effect⟩

/-- The library clears an array. -/
theorem clears (u : Usable p A) : Clears p (library A) A.strict := by
  intro I start s e write _
  have writes : Changes [(s.regs 10, (s.regs 11).toNat)] s.mem
      (LegacyBuffer.clear s.mem (s.regs 10) (s.regs 11)) :=
    .framed (LegacyBuffer.clear_frame _ _ _) (.head _)
  refine answer (n := 0) (t := ret s 0 0 0 (LegacyBuffer.clear s.mem (s.regs 10) (s.regs 11))) ?_
    free (kept_changes writes fun _ => unwritten u write) ⟨⟨rfl, rfl, rfl⟩, writes⟩
  unfold plan
  dsimp only
  rw [e.pc]
  iterate 17 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

/-- The library reports no panic. -/
theorem recovers : Recovers p (library A) A.strict depth := by
  intro I start s e
  refine answer (n := 0) (t := ret s 0 0 0 s.mem) ?_ free kept_same ⟨⟨rfl, rfl, rfl⟩, rfl, .refl⟩
  unfold plan
  dsimp only
  rw [e.pc]
  iterate 18 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

/-- The library serves the lookup of a tag. -/
theorem looks : Looks p (library A) A.strict depth := by
  intro I start key s e _ _ table zero size _ _ actual
  have same {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      readLE s.mem b n = readLE start b n := e.frame.read (span.mono fun _ h => h.2)
  have group : readLE s.mem (s.regs 11 + 16) 8 = readLE start (s.regs 11 + 16) 8 :=
    same (table.header.field 16 8 (by decide))
  have eq : plan A s = (0, tagAt s (readLE s.mem (s.regs 11 + 16) 8) key) := by
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 19 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, size, actual]
  have still : (tagAt s (readLE s.mem (s.regs 11 + 16) 8) key).mem = s.mem := by
    unfold tagAt
    dsimp only
    split <;> rfl
  refine answer eq free (by rw [still]; exact kept_same) ?_
  unfold tagAt
  dsimp only
  split
  · rename_i j found
    have lt : j < 8 := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have hit := List.find?_some found
    obtain ⟨used, hit⟩ := of_decide_eq_true hit
    have part (off n : Nat) (fits : off + n ≤ 392) := table.group.field off n fits
    rw [group] at used hit ⊢
    refine ⟨⟨rfl, rfl, rfl⟩, part _ 32 (by omega), fun _ => ?_, .refl⟩
    rcases table.entries j lt with free | ⟨other, few, len, span, bytes, value⟩
    · have byte := e.frame.same _ ((part j 1 (by omega)).2 0 (by decide)).2
      rw [show ∀ x : Word, x + BitVec.ofNat 64 0 = x from BitVec.add_zero] at byte
      rw [show word j = BitVec.ofNat 64 j from rfl, byte] at used
      exact absurd used (Nat.not_lt.mpr free)
    rw [show readLE s.mem (_ + word (8 + 48 * j)) 8 = _ from same (part _ 8 (by omega)),
      show readLE s.mem (_ + word (8 + 48 * j + 8)) 8 = _ from same (part _ 8 (by omega))] at hit
    erw [len, e.frame.argument (by
      rw [show (word other.length).toNat = _ from Nat.mod_eq_of_lt (by omega)]
      exact span.mono fun _ h => h.2), bytes] at hit
    rw [← hit]
    exact value
  exact ⟨⟨rfl, rfl, rfl⟩, zero, fun no => absurd rfl no, .refl⟩

end BtcLean.Impl.ISA.RV64.Runtime
