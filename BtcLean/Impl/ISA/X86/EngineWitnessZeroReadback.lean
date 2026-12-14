import BtcLean.Impl.ISA.X86.EngineWitnessZeroRun

/-!
  # Reading both copied errors during AMD64 Execute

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

namespace BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old live Segment separate high interval dropText copyError
  destination copyKeeps)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Tokenizer (Keeps)

set_option maxRecDepth 32768

private def immutable (x : Word) : Prop :=
  0x800000 ≤ x.toNat ∧ x.toNat < 0x1000000

private theorem fixed {a b : State} (path : CheckedTrace permissions a b) :
    Tokenizer.Keeps immutable a.mem b.mem := by
  intro x hx
  apply path.frame
  unfold immutable at hx
  simp only [permissions, RV64.EngineWitness.permissions]
  omega

/-- A reached conversion has a complete three-word header, all the
message bytes, the expected descriptor size and a matching copy. -/
def Conversion (link code ptr len : Word) (text : Array (BitVec 8)) (start stop : State) : Prop :=
  ∃ call back, CheckedTrace permissions start call ∧ call.pc = btcdAMD64ConvTBase ∧
    readLE call.mem (call.regs 4) 8 = link ∧
    call.regs 0 = readLE call.mem (btcdAMD64ErrorITabBase + 8) 8 ∧
    readLE call.mem (call.regs 0) 8 = 24 ∧
    Spend.ErrorAt call.mem (call.regs 3) code ptr len ∧
    text.size = len.toNat ∧ Mapped ptr text call.mem ∧ respond call = some back ∧
    Spend.ErrorAt back.mem (back.regs 0) code ptr len ∧ CheckedTrace permissions back stop

private theorem readCopy {start stop : State} {heap : Memory} {link code ptr len : Word}
    {protect : Word → Prop} {text : Array (BitVec 8)}
    (path : ViaConversion permissions protect respond link code ptr len start stop)
    (kept : Preserved live old 296 memory heap)
    (before : Keeps immutable heap start.mem)
    (message : Mapped ptr text memory) (size : text.size = len.toNat)
    (lowPtr : 0x800000 ≤ ptr.toNat) (fit : ptr.toNat + text.size ≤ 0x1000000) :
    Conversion link code ptr len text start stop ∧ Keeps immutable heap stop.mem := by
  obtain ⟨call, back, trace, pc, _, _, caller, _, typ, _, value, reply, _, copy, tail⟩ := path
  have same : Keeps immutable heap call.mem :=
    fun x hx => ((fixed trace) x hx).trans (before x hx)
  have keep : Keeps immutable call.mem back.mem := by
    let dst := destination (call.regs 4)
    have result : respond call =
        some (resume call dst (copyError call.mem (call.regs 3) dst)) := by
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
      Returned permissions live respond old 0 vm pair main alt regs .unknown memory
        entry.script 0 entry.cap s ∧
      Conversion (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 dropText (invoke s 0x5000) mid ∧
      Conversion (btcdAMD64CheckErrorConditionBase + 381) 10 0xad607b 44
        ZeroNopExample.falseText mid last ∧
      firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
      CheckedStep permissions last t ∧
      Rejected live memory old 0 vm (regs 5) 0x5000 (regs 14) false t ∧
      Mapped 0xad607b ZeroNopExample.falseText t.mem := by
  obtain ⟨vm, pair, main, alt, s, _, _, last, t, ret, path, decoded, step, result⟩ := rejected
  obtain ⟨_, _, _, _, success⟩ := id ret
  have kept := (returnedFrame success).kept
  have pushed : Tokenizer.Keeps immutable
      s.mem (invoke s 0x5000).mem := by
    intro x hx
    unfold immutable at hx
    change storeLE 8 s.mem (s.regs 4 - 8) 0x5000 x = s.mem x
    rw [success.2.1, BitVec.add_sub_cancel]
    apply UserSpan.store (writable (by decide : 0x7000 ≤ (regs 4).toNat)
      (by decide : (regs 4).toNat + 8 ≤ 0x9000))
    simp only [permissions, RV64.EngineWitness.permissions]
    omega
  obtain ⟨mid, first, second⟩ := path
  obtain ⟨drop, after⟩ := readCopy first kept pushed dropMessage.2 dropMessage.1
    (by decide) (by decide +kernel)
  obtain ⟨err, _⟩ := readCopy second kept after falseMessage ZeroNopExample.falseText_size
    (by decide) (by decide +kernel)
  refine ⟨vm, pair, main, alt, s, mid, last, t, ret, drop, err, decoded, step, result, ?_⟩
  have final := result.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact final.mapped (high (by decide) (by decide +kernel))
    (separate (by decide) (by decide +kernel) (by decide +kernel)) falseMessage

end BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop
