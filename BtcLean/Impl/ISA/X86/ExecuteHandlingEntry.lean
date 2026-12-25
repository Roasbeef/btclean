import BtcLean.Impl.ISA.X86.ExecuteCalls
import BtcLean.Impl.ISA.X86.ExecuteHandling
import BtcLean.Impl.ISA.X86.ExecuteLoopEnv
import BtcLean.Impl.ISA.X86.ExecuteReceiver
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # From Step to the routine of a counted opcode on x86-64

  Checked claims:
  * A counted opcode with a direct call reaches its routine from the entry of
    Step, for every script, depth and count.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept field_apart)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory}
  {old fs vm pair main bp ra g data index capacity ordinal dest link : Word}
  {bytes rest : List UInt8} {pos cap d count : Nat} {byte : UInt8} {t u w v : State}

/-- The tokenizer still reads the same script if its record and the live bytes
are unchanged. -/
theorem LoopEnv.input (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data capacity bytes)
    (input : Input heap (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) {out : Memory} (kept : Preserved live old 296 m out)
    (same : ∀ (off : Word) (n : Nat), 176 ≤ off.toNat → off.toNat + n ≤ 264 →
      readLE out (vm + off) n = readLE heap (vm + off) n) :
    Input out (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, env.parser.afterTables ctx.outside kept, ?_, ?_,
    (env.setup.after kept).disabled⟩
  · exact (same 176 8 (by decide) (by decide)).trans input.view.basePtr
  · rw [BitVec.add_assoc, same _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.view.size
  · rw [BitVec.add_assoc, same _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.view.cursor
  · exact fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)
  · rw [BitVec.add_assoc, same _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.capacity
  · rw [BitVec.add_assoc, same _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.clear

/-- The dispatch of a counted opcode keeps the other fields of the engine. -/
theorem AtCounted.engineKept
    (at_ : AtCounted live m old fs vm main bp ra g data index bytes pos cap d count ordinal byte
      t u w)
    (path : ReadOpcode p t (child old) vm data bytes pos cap ⟨byte, []⟩ rest ordinal (word count) u)
    (apart : DisjointRead (child old) 440 vm 440) : EngineKept vm t.mem w.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := at_.handler
  change w.mem = nopOutputAt u.mem (child old) vm (count + 1) at mem
  intro off k fits token_ _ charge
  have frame := apart.field off k fits
  rw [mem]
  exact (nopOutputAt_read _ (fun i hi => le_trans (by decide) (frame i hi))
    (field_apart (at_ := 376) (size := 8) fits (by omega) (by decide)) _).trans
    (path.kept frame (field_apart (at_ := 176) (size := 88) fits (by omega) (by decide)))

/-- A counted opcode reaches its routine. -/
theorem PushReady.handle (env : LoopEnv p live m old g vm pair main)
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal (word count) t)
    (ctx : ParseInput p live m old g data capacity bytes) (call : DirectCall byte dest link)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d ≤ 1000)
    (op : bytes[pos]'ready.remaining.1 = byte) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    CheckedArrives p t (Handling live m old fs vm main bp ra g data index bytes pos
      capacity.toNat d count ordinal dest link t.mem) := by
  obtain ⟨parsed, u, path, -, w, run, at_⟩ := ready.enterCountedUsing env.held env.setup env.images
    env.parser ctx env.code env.free env.clear env.outside bound charge depth op call.counted.1
    call.counted.2.1 call.counted.2.2
    fun kept => call.enabled (env.targets.after kept).1 env.targets.2.1
  obtain ⟨branch, target, jump⟩ := call.call
  obtain ⟨-, v, go, entry⟩ := at_.enterHandler env.code env.frame depth target jump
  have gap := (env.access ctx).apart
  have low : dupBase (child old) + 128 = child old - 72 := by
    rw [dupBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have mem := entry.memory
  rw [low] at mem
  have upper (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE v.mem (child old + off) n = readLE w.mem (child old + off) n := by
    rw [mem]
    refine DisjointRead.read_store ?_ _ _
    rw [show child old - 72 = child old + 18446744073709551544#64 from
      BitVec.sub_eq_add_neg _ _]
    refine DisjointRead.atOffsets _ fun i => ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE v.mem (vm + off) n = readLE w.mem (vm + off) n := by
    simpa [word] using entry.engine off.toNat n fits
  have links := at_.links gap
  refine ⟨parsed, by rw [ready.entry.1]; decide, v, path.trace.trans (run.trans go), {
    entry := ⟨entry.pc, entry.top.trans low, entry.thread.1, entry.thread.2, entry.zero.1,
      entry.zero.2, entry.receiver⟩
    record := by rw [List.getD_eq_getElem _ _ ready.remaining.1, op]; exact entry.op
    link := (low.trans rfl).symm ▸ entry.top ▸ entry.link
    links := by simpa (disch := decide) only [upper] using links
    saved := by simpa (disch := decide) only [SavedCalls, upper] using at_.saved
    receiver := (upper 360 8 (by decide)).trans (at_.receiver path gap)
    kept := entry.kept
    context := by simpa (disch := decide) only [PushContext, field] using at_.context
    header := ?_
    input := env.input ctx at_.next entry.kept fun off n _ fits => field off n (by omega)
    err := (field 256 8 (by decide)).trans at_.err
    position := (field 160 8 (by decide)).trans at_.position
    current := (congrArg (BitVec.truncate 32) (field 208 4 (by decide))).trans at_.current
    charged := (field 376 8 (by decide)).trans at_.charged
    previous := entry.previous
    engine := fun off k fits a b c =>
      (entry.engine off k fits).trans (at_.engineKept path gap off k fits a b c) }⟩
  have head := at_.header
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, field] at head ⊢
  exact head

end BtcLean.Impl.ISA.X86.Execute
