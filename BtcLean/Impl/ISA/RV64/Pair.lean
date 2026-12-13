import BtcLean.Impl.ISA.RV64.LogThree
import BtcLean.Impl.ISA.PointerUpdate

/-!
  # Two-word barrier calls in the RV64 tokenizer

  The opcode, data and error updates have distinct continuations.
  The same reservation helper serves each one.

  Checked claims:
  * All seven sites enter the two-word stub with the saved link
    pointing to the corresponding continuation.
  * The continuation writes both values to the reserved slots
    before updating the receiver.
-/

namespace BtcLean.Impl.ISA.RV64.Next.Pair

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The enabled branch loads the overwritten pointer at this address. -/
def branch : PointerUpdate → Word
  | .directOpcode => btcdRV64NextBase + 254
  | .directData => btcdRV64NextBase + 318
  | .prefixOpcode => btcdRV64NextBase + 820
  | .prefixData => btcdRV64NextBase + 868
  | .failure .direct => btcdRV64NextBase + 444
  | .failure .header => btcdRV64NextBase + 1082
  | .failure .payload => btcdRV64NextBase + 764

/-- The call returns to the sequence filling the granted slots. -/
def link : PointerUpdate → Word
  | .directOpcode => btcdRV64NextBase + 262
  | .directData => btcdRV64NextBase + 326
  | .prefixOpcode => btcdRV64NextBase + 828
  | .prefixData => btcdRV64NextBase + 876
  | .failure .direct => btcdRV64NextBase + 452
  | .failure .header => btcdRV64NextBase + 1090
  | .failure .payload => btcdRV64NextBase + 772

/-- The enabled and disabled branches join at the actual receiver store. -/
def joinPC : PointerUpdate → Word
  | .directOpcode => btcdRV64NextBase + 270
  | .directData => btcdRV64NextBase + 334
  | .prefixOpcode => btcdRV64NextBase + 836
  | .prefixData => btcdRV64NextBase + 884
  | .failure .direct => btcdRV64NextBase + 460
  | .failure .header => btcdRV64NextBase + 1098
  | .failure .payload => btcdRV64NextBase + 780

/-- The pointer overwritten by the next receiver store. -/
def previous (r : Nat → Word) (m : Memory) : PointerUpdate → Word
  | .directOpcode | .prefixOpcode => readLE m (r 10 + 40) 8
  | .directData | .prefixData => readLE m (r 10 + 48) 8
  | .failure _ => readLE m (r 6 + 80) 8

/-- Loading the old pointer updates this register before the call. -/
def staged (r : Nat → Word) (m : Memory) (kind : PointerUpdate) : Nat → Word :=
  put r (match kind with
    | .directOpcode | .prefixOpcode => 6
    | _ => 5) (previous r m kind)

/-- The two words stored by the caller, in increasing address order. -/
def values (r : Nat → Word) : PointerUpdate → List Word
  | .directOpcode | .prefixOpcode => [r 5, r 6]
  | .directData => [r 6, r 5]
  | .prefixData => [r 9, r 5]
  | .failure _ => [r 10, r 5]

/-- For either kind of push and each malformed input, the linked
call enters the two-word stub with the correct continuation. -/
theorem call (r : Nat → Word) (m : Memory) (kind : PointerUpdate)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (tramp : Mapped btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline m) :
    Arrives ⟨branch kind, r, m⟩ (fun t =>
      t.pc = Barrier.entry false ∧
      t.mem = m ∧ t.regs 1 = link kind ∧
      ∀ i, i ≠ 31 → i ≠ 1 → t.regs i = staged r m kind i) := by
  have enter (regs : Nat → Word) (ra : Word) :
      Arrives ⟨btcdRV64GCWriteBarrier2TrampolineBase, put regs 1 ra, m⟩ (fun t =>
        t.pc = Barrier.entry false ∧ t.mem = m ∧ t.regs 1 = ra ∧
        ∀ i, i ≠ 31 → i ≠ 1 → t.regs i = regs i) := by
    obtain ⟨t, path, pc, mem, keep⟩ := Trampoline.gcWriteBarrier2 tramp (put regs 1 ra)
    refine ⟨t, path, pc, mem, keep 1 (by decide), ?_⟩
    intro i h ne
    rw [keep i h, put_apply]
    simp [ne]
  cases kind <;> (try rename_i why; cases why) <;>
    dsimp only [branch, link, staged, previous] <;> rv_block mapped <;> apply enter

/-- Each continuation writes the new and old pointer into consecutive
slots and then reaches the receiver store. -/
theorem fill (r : Nat → Word) (m : Memory) (kind : PointerUpdate)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (safe : DisjointRead (r 24) 16 btcdRV64NextBase btcdRV64Next.size) :
    let out := Spill.save (r 24) 0 m (values r kind)
    Reaches ⟨link kind, r, m⟩
      ⟨joinPC kind, r, out⟩ := by
  have first : DisjointRead (r 24) 8 btcdRV64NextBase btcdRV64Next.size := fun i hi =>
    le_trans (by decide : 8 ≤ 16) (safe i hi)
  have one := mapped.afterStore 8 ((values r kind).headD 0) first
  apply show ∀ {s t : State}, Arrives s (· = t) → Reaches s t from by
    rintro s t ⟨_, path, rfl⟩
    exact path
  cases kind <;> (try rename_i why; cases why) <;>
    dsimp only [link, joinPC, values] at one ⊢ <;>
    rv_block mapped <;>
    rv_block one <;>
    simp only [Spill.save, show (r 24) + word 0 = (r 24) from BitVec.add_zero _] <;>
    exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.RV64.Next.Pair
