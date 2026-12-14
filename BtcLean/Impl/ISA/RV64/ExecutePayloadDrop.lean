import BtcLean.Impl.ISA.RV64.ExecutePayloadFrame
import BtcLean.Impl.ISA.RV64.ExecutePayloadView

/-!
  # The RV64 Step boundary after a single data push

  A single direct or prefixed push has opcode index zero but
  consumes the entire byte string. The linked stack limit check
  reads one main and zero alternate items.

  Checked claims:
  * Step compares the real byte cursor with the locking length
    and advances the opcode index from zero to one.
  * The path from Execute entry reaches the DropN call with a
    zero argument and a protected singleton payload.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

variable {buf len capacity : Word} {token : Script.Token} {pk rest : List UInt8}
  {step u : State}

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- A complete first push passes the stack checks and reaches
DropN with the alternate stack empty and opcode index one. -/
theorem AfterPush.toDrop
    (done : AfterPush heap (dispatchBase old) vm main g data 0 1003 0 n token t)
    (post : PushPost t.mem (base old) vm data pk 0 n 0 0 token)
    (single : SingletonData live m old vm main ra buf len capacity t.mem)
    (nil : readLE t.mem (vm + 248) 8 = 0) (full : pk.length = token.byteSize)
    (bound : pk.length ≤ 10000) (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data cap pk) :
    CheckedArrives p t (DropAt t.mem (base old) vm g 1) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, ok, _, _, _, _, _, _⟩ := done
  obtain ⟨view, _, _, idx, _⟩ := post
  obtain ⟨calls, _, head, _, alt, depth, _, kept⟩ := single
  dsimp only at addr top thread ok view idx calls head alt depth kept nil ⊢
  subst pc
  rw [pushTop] at top
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE out (vm + 296) 8 = 1 := by simpa [BitVec.add_assoc] using head.2.1
  obtain ⟨⟨pc, a, mem⟩, run, ready, stack, tg, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) engine.1.2.1 engine.2.2.1
      top ok calls.2.2.1 one alt
  dsimp only at ready stack tg receiver same
  subst pc mem
  have cursor : signed32 (readLE out (vm + 204) 4) = (pk.length : Int) := by
    rw [full]
    simpa [BitVec.add_assoc] using view.cursor
  obtain ⟨u, path, result⟩ :=
    terminalDone method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 engine.2.2.1 receiver idx nil
      (cursor.trans (signedLength view bound).symm) depth alt
  rw [stack, tg, thread] at result
  exact ⟨u, run.trans path, result⟩

/-- From Execute entry the first push of the entire locking script
reaches DropN. Its stack slice aliases the represented operand, and
the preserved singleton is ready for the remaining Step checks. -/
theorem FirstPush.payloadDrop
    (req : FirstPush p live m old vm main ra (r 27) (r 10) pk (r 12).toNat token [] s t)
    (success : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (nonempty : 0 < pk.length) (bound : pk.length ≤ 10000)
    (parsed : Script.Token.read pk[0] (pk.drop 1) = some (token, []))
    (positive : 0 < token.data.length) :
    let buf := sliceBase (r 10) 0 (r 12).toNat token.opcode
    let capacity := sliceCapacity 0 (r 12).toNat token.opcode
    PayloadView p live m old buf token.data ∧
    ∃ w, CheckedTrace p (invoke s ra) w ∧
      SingletonData live m old vm main ra buf (word token.data.length) capacity w.mem ∧
      CheckedArrives p w (DropAt w.mem (base old) vm (r 27) 1) := by
  obtain ⟨step, initial, entry, path, calls, _, kept, push⟩ := req
  have engine := (returnedFrame success).engine
  have layout := ReadLayout.ofParser env images image ctx engine clear free
  have view := path.payloadView layout ctx kept nonempty parsed positive
  have beginRun := initial.trans path.trace
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := path
  obtain ⟨_, start, _, _, _, dispatch, _, returned, _, _, _, _, _,
    _, w, opcode, _, last, done, post, _⟩ := push
  rw [pushTop] at post
  obtain ⟨single, nil⟩ := done.singleton post read entry calls kept success clear item free frame
  have complete : pk.length = token.byteSize := by simpa using read.1
  exact ⟨view, w, beginRun.trans (start.trans
    ((dispatch.tail returned).trans (opcode.tail last))), single,
    done.toDrop post single nil complete bound engine env images ctx⟩

end BtcLean.Impl.ISA.RV64.Execute
