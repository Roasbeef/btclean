import BtcLean.Impl.ISA.RV64.EngineSetup

/-!
  # Setting the RV64 P2SH marker

  After a successful push-only call the constructor marks the
  engine before allocating the script headers.

  Checked claims:
  * The P2SH marker is one after the single-byte store.
  * The linked return path reaches the allocator trampoline and
    requests the two script headers without other memory changes.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r args : Nat → Word} {live : Word → Prop}
  {sp vm script len cap : Word} {sig pk : List UInt8}

/-- Set the P2SH marker in the Go engine. -/
def mark (m : Memory) (vm : Word) : Memory := storeLE 1 m (vm + 82) 1

/-- The entire engine retains its prior initialized contents
except for the P2SH marker at offset 82. -/
def Marked (m : Memory) (vm : Word) (r : Nat → Word) : Prop :=
  ∃ before, Initialized before vm r ∧ ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
    readLE m (vm + off) n = readLE (mark before vm) (vm + off) n

/-- The P2SH marker of a marked engine is one. -/
theorem Marked.marker (init : Marked m vm r) : readLE m (vm + 82) 1 = 1 := by
  obtain ⟨before, _, same⟩ := init
  rw [same _ _ (by decide)]
  simp [mark, readByte, storeLE]

/-- After the successful push-only return the constructor marks
the engine and requests storage for the two script headers. -/
theorem markHash (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (jumpSafe : DisjointRead vm 440 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (access : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (slot : readLE m (sp + 192) 8 = vm) (stack : r 2 = sp) (yes : r 10 = 1) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 582, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64NewEngineBase + 682 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptPairTypeBase ∧
      t.mem = mark m vm) := by
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  simp only [stack, slot]
  iterate 4 refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have frame : Framed m (storeLE 1 m (vm + 82) 1) vm 440 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := frame.mapped safe mapped
  have trampoline := frame.mapped jumpSafe jump
  rv_block current
  rv_block current
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block trampoline
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.NewEngine
