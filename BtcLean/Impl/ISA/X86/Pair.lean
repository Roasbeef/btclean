import BtcLean.Impl.ISA.X86.LogThree
import BtcLean.Impl.ISA.PointerUpdate

/-!
  # Two-word barrier calls in the x86-64 tokenizer

  The opcode, data and error updates have distinct continuations.
  The same reservation helper serves each one.

  Checked claims:
  * All seven sites enter the two-word stub with the saved link
    pointing to the corresponding continuation.
  * The continuation writes both values to the reserved slots
    before updating the receiver.
-/

namespace BtcLean.Impl.ISA.X86.Next.Pair

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The enabled branch loads the overwritten pointer at this address. -/
def branch : PointerUpdate → Word
  | .directOpcode => btcdAMD64NextBase + 226
  | .directData => btcdAMD64NextBase + 307
  | .prefixOpcode => btcdAMD64NextBase + 869
  | .prefixData => btcdAMD64NextBase + 923
  | .failure .direct => btcdAMD64NextBase + 455
  | .failure .header => btcdAMD64NextBase + 1172
  | .failure .payload => btcdAMD64NextBase + 809

/-- The call returns to the sequence filling the granted slots. -/
def link : PointerUpdate → Word
  | .directOpcode => btcdAMD64NextBase + 235
  | .directData => btcdAMD64NextBase + 316
  | .prefixOpcode => btcdAMD64NextBase + 878
  | .prefixData => btcdAMD64NextBase + 933
  | .failure .direct => btcdAMD64NextBase + 465
  | .failure .header => btcdAMD64NextBase + 1182
  | .failure .payload => btcdAMD64NextBase + 819

/-- The enabled and disabled branches join at the actual receiver store. -/
def joinPC : PointerUpdate → Word
  | .directOpcode => btcdAMD64NextBase + 242
  | .directData => btcdAMD64NextBase + 323
  | .prefixOpcode => btcdAMD64NextBase + 890
  | .prefixData => btcdAMD64NextBase + 940
  | .failure .direct => btcdAMD64NextBase + 472
  | .failure .header => btcdAMD64NextBase + 1189
  | .failure .payload => btcdAMD64NextBase + 826

/-- The pointer overwritten by the next receiver store. -/
def previous (r : Nat → Word) (m : Memory) : PointerUpdate → Word
  | .directOpcode | .prefixOpcode => readLE m (r 0 + 40) 8
  | .directData | .prefixData => readLE m (r 0 + 48) 8
  | .failure _ => readLE m (r 12 + 80) 8

/-- Loading the old pointer updates this register before the call. -/
def staged (r : Nat → Word) (m : Memory) (kind : PointerUpdate) : Nat → Word :=
  put r (match kind with
    | .directOpcode => 6
    | .failure _ => 1
    | _ => 2) (previous r m kind)

/-- The two words stored by the caller, in increasing address order. -/
def values (r : Nat → Word) (m : Memory) : PointerUpdate → List Word
  | .directOpcode => [r 7, r 6]
  | .prefixOpcode => [readLE m (r 4 + 72) 8, r 2]
  | .directData | .prefixData => [r 1, r 2]
  | .failure _ => [r 0, r 1]

/-- The prefixed case reloads its saved record after the helper returns. -/
def resumeRegs (r : Nat → Word) (m : Memory) : PointerUpdate → Nat → Word
  | .prefixOpcode => put r 3 (readLE m (r 4 + 72) 8)
  | _ => r

/-- For either kind of push and each malformed input, the linked
call enters the two-word stub with the correct continuation. -/
theorem call (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (kind : PointerUpdate)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m) :
    Arrives ⟨branch kind, r, f, m, fs⟩ (fun t =>
      t.pc = Barrier.entry false ∧
      t.mem = store64 m (r 4 - 8) (link kind) ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 8 ∧
      ∀ i, i ≠ 4 → t.regs i = staged r m kind i) := by
  cases kind <;> (try rename_i why; cases why) <;>
    dsimp only [branch, link, staged, previous] <;> x86_block mapped <;>
    simp only [zeroAdd] <;>
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_⟩ <;>
    intro i h <;> simp [put_apply, h]

/-- Each continuation writes the new and old pointer into consecutive
slots and then reaches the receiver store. -/
theorem fill (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (kind : PointerUpdate)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (safe : DisjointRead (r 11) 16 btcdAMD64NextBase btcdAMD64Next.size) :
    let out := Spill.save (r 11) 0 m (values r m kind)
    Reaches ⟨link kind, r, f, m, fs⟩
      ⟨joinPC kind, resumeRegs r m kind, f, out, fs⟩ := by
  have first : DisjointRead (r 11) 8 btcdAMD64NextBase btcdAMD64Next.size := fun i hi =>
    le_trans (by decide : 8 ≤ 16) (safe i hi)
  have one := mapped.afterStore 8 ((values r m kind).headD 0) first
  apply show ∀ {s t : State}, Arrives s (· = t) → Reaches s t from by
    rintro s t ⟨_, path, rfl⟩
    exact path
  cases kind <;> (try rename_i why; cases why) <;>
    dsimp only [link, joinPC, values, resumeRegs] at one ⊢ <;>
    x86_block mapped <;>
    simp only [zeroAdd, show r 11 + 0 = r 11 from BitVec.add_zero _] <;>
    x86_block one <;>
    simp only [zeroAdd, Spill.save, show (r 11) + word 0 = (r 11) from BitVec.add_zero _] <;>
    exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.Next.Pair
