import BtcLean.Impl.ISA.X86.EvalLegacyOutputNext

/-!
  # Two four-byte arguments at the end of x86-64 SignatureHash

    The lock time comes from the transaction pointer. The method comes
  from the saved unmasked argument. Both use the existing SHA writer,
  with distinct temporaries and distinct return addresses.

  Checked claims:
  * The lock-time load at +981 is copied to +136 on the stack and returns to +1013.
  * The method load at +1013 is copied to +128 and returns to +1045.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- One four-byte local copy followed by the nested return address. -/
def trailerMemory (m : Memory) (sp offset value link : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + offset) (resize false value)) (sp - 8) link

/-- Every final field reaches the same SHA writer with its own value,
temporary address, width and continuation. -/
def TrailerCall (m : Memory) (sp fs : Word) (r : Nat → Word)
    (target offset value link : Word) (t : State) : Prop :=
  t.pc = target ∧ t.fsBase = fs ∧ t.mem = trailerMemory m sp offset value link ∧
    t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 13 = r 13 ∧ t.regs 12 = r 12 ∧
    t.regs 7 = r 13 ∧ t.regs 6 = sp + offset ∧ t.regs 2 = 4

/-- The first linked call copies the original transaction's lock time
and passes four bytes at stack displacement 136. -/
theorem lockTimeCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (read : UserSpan p.readable (r 15 + 52) 4)
    (save : UserSpan p.writable (sp + 136) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 981, r, f, m, fs⟩
      (TrailerCall m sp fs r (base + 98272) 136 (readLE m (r 15 + 52) 4) (base + 1013)) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨read, save, ?_⟩
  have stored := Eval.mapStore (v := resize false (readLE m (r 15 + 52) 4)) code ex save
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The second linked call takes the original four-byte method at
displacement 44, copies it to 128 and reaches the same writer. -/
theorem methodCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (read : UserSpan p.readable (sp + 44) 4)
    (save : UserSpan p.writable (sp + 128) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 1013, r, f, m, fs⟩
      (TrailerCall m sp fs r (base + 98272) 128 (readLE m (sp + 44) 4) (base + 1045)) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨read, save, ?_⟩
  have stored := Eval.mapStore (v := resize false (readLE m (sp + 44) 4)) code ex save
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
