import BtcLean.Impl.ISA.RV64.ExecuteEngineFields
import BtcLean.Impl.ISA.X86.ExecuteLoopEnv
import BtcLean.Impl.ISA.X86.ExecutePushIteration
import BtcLean.Impl.ISA.X86.ExecuteReceiver
import BtcLean.Impl.ISA.X86.ExecuteStepped
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # A data push as one step of the loop on x86-64

  Checked claims:
  * A dispatched push keeps the engine's other fields.
  * Every push of up to 520 bytes leads from the entry of Step to its test of
    the outcome, with the token on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept field_apart)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {sp slots : Nat}
  {old fs vm pair main bp ra g data index capacity ordinal count : Word} {bytes rest : List UInt8}
  {pos cap d : Nat} {token : Script.Token} {s t u : State}

/-- A dispatched push keeps the other fields of the engine. -/
theorem PushedSlice.engineKept {sp : Word}
    (done : PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t)
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (away : DisjointRead (StackPush.slot main d) 24 vm 440)
    (apart : DisjointRead sp 440 vm 440) : EngineKept vm s.mem t.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := done.back
  intro off k fits token_ depth _
  have frame := apart.field off k fits
  rw [mem]
  exact (pushMemory_read (fun i hi => le_trans (by decide) (frame i hi))
    (field_apart (at_ := 296) (size := 8) fits (by omega) (by decide)) (away.field off k fits)
    _ _ _ _).trans
    (path.kept frame (field_apart (at_ := 176) (size := 88) fits (by omega) (by decide)))

/-- A dispatched push keeps the address of the tokenizer in Step's frame. -/
theorem PushedSlice.receiver {sp : Word}
    (done : PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t)
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (away : DisjointRead (StackPush.slot main d) 24 sp 440)
    (apart : DisjointRead sp 440 vm 440) : readLE t.mem (sp + 360) 8 = vm + 176 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := done.back
  rw [mem]
  exact (pushMemory_read (receiver_low sp)
    ((apart.flip.storeField 296 8 (by decide)).field 360 8 (by decide))
    (away.field 360 8 (by decide)) _ _ _ _).trans (path.receiver apart)

/-- A data push leads to the next test of the outcome. -/
theorem PushReady.pushed (env : LoopEnv p live m old g vm pair main)
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (room : d < 1003) (bound : bytes.length ≤ 10000)
    (read : Script.Token.read (getElem bytes pos ready.remaining.1) (bytes.drop (pos + 1)) =
      some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) :
    CheckedArrives p t (fun w =>
      Stepped live m old fs vm main bp ra g data index bytes (pos + token.byteSize) capacity.toNat
        (d + 1) ordinal count w ∧
      EngineKept vm t.mem w.mem ∧ PushItem p w.mem main data bytes.length pos capacity.toNat d
        token ∧
      ∀ off n : Nat, off + n ≤ 24 * d →
        readLE w.mem (main + word off) n = readLE t.mem (main + word off) n) := by
  obtain ⟨-, -, u, path, back⟩ := ready.pushData env.held env.setup env.images env.parser ctx
    env.code env.free env.clear env.outside room bound read push limit
  refine arrives_bind ⟨by rw [ready.entry.1]; decide, u, path.trace, rfl⟩ fun _ eq => ?_
  subst eq
  refine arrives_mono back.arrives fun w after => ?_
  have space := env.space ctx room
  have gap := (env.access ctx).apart
  have away := space.away.storeField (24 * d) 24 space.fits
  obtain ⟨pc, top, -, thread, seg, lo, hi, nil, -, -, header, -⟩ := after.done.back
  exact ⟨{
    entry := ⟨pc, top, thread.trans ready.entry.2.2.2.2.1, seg.trans ready.entry.2.2.2.2.2.1, lo,
      hi, nil⟩
    saved := after.saved
    receiver := after.done.receiver path
      (env.outside.storeField (24 * d) 24 (by omega)) gap
    kept := after.kept
    context := after.done.context path space gap ready.context
    header := header
    input := after.done.next
    err := after.err
    position := after.done.position
    current := after.done.index
    charged := after.done.charged }, after.done.engineKept path away gap, after.item,
    after.done.previous⟩

end BtcLean.Impl.ISA.X86.Execute
