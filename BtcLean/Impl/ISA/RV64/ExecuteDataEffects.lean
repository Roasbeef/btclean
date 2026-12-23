import BtcLean.Impl.ISA.RV64.ExecutePushAgain
import BtcLean.Impl.ISA.RV64.ExecutePushPath
import BtcLean.Impl.ISA.RV64.ExecuteNilStep

/-!
  # The RV64 repeated Step accepts an empty item

  Checked claims:
  * Data pushes update the selected slot, the cursor and the engine
    control fields while preserving earlier items.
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
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- At a repeated Step, the measured push returns all previous slots
and the newly selected slice, including OP_0 above an existing prefix. -/
theorem PushReady.pushDataEffects
    (ready : PushReady live m old vm main ra (r 27) data index bytes pos capacity.toNat
      d ordinal count step)
    (valid : index = 0 ∨ index = 1)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (space : d < 1003) (size : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (whole : Spend.Parses (bytes.drop pos))
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (kind : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (bounded : token.data.length ≤ 520) :
    rest = bytes.drop (pos + token.byteSize) ∧ Spend.Parses rest ∧
    CheckedArrives p step (fun w =>
      PushAfter live m old vm main ra (r 27) data index bytes (pos + token.byteSize)
        capacity.toNat (d + 1) ordinal count w ∧
      PushItem p live m old main data d pos capacity.toNat token w.mem ∧
      PriorSlots main d step.mem w.mem ∧ PushControl vm step.mem w.mem ∧
      ∃ out, ReadEffects step.mem out (base old) vm ∧
        AfterPush out (dispatchBase old) vm main (r 27) data d 1003 pos
          capacity.toNat token w) := by
  rcases kind with ⟨lo, hi⟩ | nil
  · exact ready.pushEffects valid success env images image ctx code dispatch table
      clear free frame array space size inside whole parsed lo hi bounded
  have hi : token.opcode.toNat ≤ 78 := by rw [nil]; decide
  obtain ⟨pc, rs, out⟩ := step
  have addr : pc = btcdRV64EngineStepBase := ready.pc
  subst pc
  have tg : rs 27 = r 27 := ready.thread
  have engine := (returnedFrame success).engine
  have items := success.2.2.2.2.2.2.2.1
  have layout := ReadLayout.ofParser env images image ctx engine clear free
  have access : ReadLayout p (base old) vm (rs 27) data bytes := by rw [tg]; exact layout
  have h := (pushStackOfReturn success env ctx free clear frame array).atDepth space
  have guard : readLE out (r 27 + 16) 8 = readLE m (r 27 + 16) 8 :=
    ready.kept _ _ image.guard image.apart
  have room : (readLE out (rs 27 + 16) 8).toNat < (base old).toNat := by
    rw [tg, guard]
    exact (enough ctx.access.layout.write env.write image.room).2.2
  obtain ⟨t, _, path⟩ :=
    readStepOfRead access (images.method.after ready.kept).1 (image.next.after ready.kept).1
      ready.link ready.top ready.receiver room ready.fields.1 ready.fields.2.1 valid
      ready.input ready.previous ready.opcode ready.charged inside (by omega)
      ctx.fits ctx.limit parsed
  rw [tg] at path
  have outside (a : Word) (k : Nat) (span : Span live a k) (away : DisjointRead old 296 a k) :=
    pushApart (frame.outside _ _ span away) (free _ _ span away)
  have dispatchRoom' : (readLE out (r 27 + 16) 8).toNat < (dispatchBase old + 104).toNat := by
    rw [guard]
    exact dispatchRoom ctx.access.layout.write image.room
  obtain ⟨_, _, tap, depth, minimal, _⟩ := ready.fields
  have original := path
  rw [← pushTop old] at path layout
  have pushed := path.pushBy layout inside ctx.fits ctx.limit parsed h
    (code.after ready.kept).1 code.2.1 (dispatch.after ready.kept).1 dispatch.2.1
    (engine.apart image.guard) (outside _ _ image.guard image.apart) dispatchRoom' table
    (outside _ _ image.records ctx.outside.2.2.1) (outside _ _ ctx.backing ctx.outside.1)
    (engine.apart ctx.backing) (items.apart (ctx.backing.mono fun _ h => Or.inl (Or.inl h)))
    (array.storeField 176 296 (by decide)) ready.header tap depth minimal
    (fun req mapped body room off now _ _ _ =>
      req.resumeNil h mapped dispatch.2.1 body code.2.1 layout.guard
        (outside _ _ image.guard image.apart) room table
        (outside _ _ image.records ctx.outside.2.2.1) off now nil) hi bounded
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
  rw [pushTop] at post
  have effects := post.2.2.2.2.2.2.2.2.2.2
  exact pushed.afterEffects original ready.fields
    (effects.refreshCalls ready.calls (separate clear).1)
    (effects.refreshLive ready.kept free engine) env image ctx engine items clear free frame
    h array inside parsed whole

end BtcLean.Impl.ISA.RV64.Execute
