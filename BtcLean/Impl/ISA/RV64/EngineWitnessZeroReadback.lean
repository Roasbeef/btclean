import BtcLean.Impl.ISA.RV64.EngineWitnessZeroRun

/-!
  # Reading both copied errors during RV64 Execute

  The linked conversion calls name different error messages.
  Their headers and the pointed-to bytes are checked at each
  request, before a later copy can reuse the same destination.
  The strings and descriptor size are supplied as fixture data.

  Checked claims:
  * The actual type arguments match the linked itab and each
    type descriptor says 24 bytes.
  * The drop request sees the full 46-byte message and error 28.
  * The final request sees the full 44-byte message and error 10.
  * Both copies preserve the three header words and the second
    error reaches the public return.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.ZeroNop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Tokenizer (Keeps)

set_option maxRecDepth 32768

private def immutable (x : Word) : Prop :=
  0x400000 ≤ x.toNat ∧ x.toNat < 0x1000000

private theorem fixed {a b : State} (path : CheckedTrace permissions a b) :
    Tokenizer.Keeps immutable a.mem b.mem := by
  intro x hx
  apply path.frame
  unfold immutable at hx
  unfold permissions
  dsimp only
  omega

/-- A reached conversion has a complete three-word header, all the
message bytes, the expected descriptor size and a matching copy. -/
def Conversion (link code ptr len : Word) (text : Array (BitVec 8)) (start stop : State) : Prop :=
  ∃ call back, CheckedTrace permissions start call ∧ call.pc = btcdRV64ConvTBase ∧
    call.regs 1 = link ∧
    call.regs 10 = readLE call.mem (btcdRV64ErrorITabBase + 8) 8 ∧
    readLE call.mem (call.regs 10) 8 = 24 ∧
    Spend.ErrorAt call.mem (call.regs 11) code ptr len ∧
    text.size = len.toNat ∧ Mapped ptr text call.mem ∧ respond call = some back ∧
    Spend.ErrorAt back.mem (back.regs 10) code ptr len ∧ CheckedTrace permissions back stop

private theorem readCopy {start stop : State} {heap : Memory} {link code ptr len : Word}
    {protect : Word → Prop} {text : Array (BitVec 8)}
    (path : ViaConversion permissions protect respond link code ptr len start stop)
    (kept : Preserved live old 296 memory heap)
    (before : Keeps immutable heap start.mem)
    (message : Mapped ptr text memory) (size : text.size = len.toNat)
    (lowPtr : 0x400000 ≤ ptr.toNat) (fit : ptr.toNat + text.size ≤ 0x1000000) :
    Conversion link code ptr len text start stop ∧ Keeps immutable heap stop.mem := by
  obtain ⟨call, back, trace, pc, _, _, caller, typ, _, value, reply, _, copy, tail⟩ := path
  have same : Keeps immutable heap call.mem :=
    fun x hx => ((fixed trace) x hx).trans (before x hx)
  have keep : Keeps immutable call.mem back.mem := by
    let dst := destination (call.regs 2)
    have result : respond call =
        some (resume call dst (copyError call.mem (call.regs 11) dst)) := by
      simp only [respond, pc, typ]
      rfl
    rw [result] at reply
    cases reply
    intro x hx
    exact copyKeeps _ _ _ x (lt_of_lt_of_le hx.2 (by decide))
  refine ⟨⟨call, back, trace, pc, caller, ?_, ?_, value, size, ?_, reply,
    copy.fields value, tail⟩,
    fun x hx => ((fixed tail) x hx).trans ((keep x hx).trans (same x hx))⟩
  · exact typ.trans ((same.read (interval (by decide) (fun _ lo hi =>
      ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩))).trans
        ((kept _ _ (high (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))).trans errorSize.1)).symm
  · rw [typ]
    exact (same.read (interval (by decide) (fun _ lo hi =>
      ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩))).trans
        ((kept _ _ (high (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))).trans errorSize.2.2)
  apply same.mapped
  · exact interval (by omega) (fun _ lo hi => ⟨lowPtr.trans lo, hi.trans_le fit⟩)
  have outside : old.toNat + 296 ≤ ptr.toNat := le_trans (by decide) lowPtr
  exact kept.mapped (high (by omega) (by omega))
    (separate (by decide) (by omega) (.inl outside)) message

/-- One concrete constructor and Execute path reaches both error
copies in order with all message bytes present. Execute returns
the false error and the checked 44-byte message remains intact. -/
theorem readbacks :
    ∃ vm pair main alt s mid last t,
      Returned permissions live respond old vm pair main alt regs memory
        entry.script 0 entry.cap s ∧
      Conversion (btcdRV64DropNBase + 82) 28 0x5b0457 46 dropText (invoke s 0x5000) mid ∧
      Conversion (btcdRV64CheckErrorConditionBase + 340) 10 0x5ae763 44
        ZeroNopExample.falseText mid last ∧
      (∃ k, fetch last = some (.jalr 0 1 0, k)) ∧ CheckedStep permissions last t ∧
      Rejected live memory old vm 0x5000 (regs 27) false t ∧
      Mapped 0x5ae763 ZeroNopExample.falseText t.mem := by
  obtain ⟨vm, pair, main, alt, s, _, _, last, t, ret, path, decoded, step, result⟩ := rejected
  obtain ⟨_, _, _, _, success⟩ := id ret
  have kept := (returnedFrame success).kept
  have pushed : Keeps immutable s.mem (invoke s 0x5000).mem := fun _ _ => rfl
  obtain ⟨mid, first, second⟩ := path
  obtain ⟨drop, after⟩ := readCopy first kept pushed dropMessage.2 dropMessage.1
    (by decide) (by decide +kernel)
  obtain ⟨err, _⟩ := readCopy second kept after falseMessage ZeroNopExample.falseText_size
    (by decide) (by decide +kernel)
  refine ⟨vm, pair, main, alt, s, mid, last, t, ret, drop, err, decoded, step, result, ?_⟩
  have final := result.2.2.2.2.2.2.2.2.1
  exact final.mapped (high (by decide) (by decide +kernel))
    (separate (by decide) (by decide +kernel) (by decide +kernel)) falseMessage

end BtcLean.Impl.ISA.RV64.EngineWitness.ZeroNop
