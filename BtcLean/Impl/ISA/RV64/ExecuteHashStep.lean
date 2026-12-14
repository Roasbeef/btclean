import BtcLean.Impl.ISA.RV64.ExecuteHashState

/-!
  # OP_HASH160 from a live Step on RV64

  The source opcode may follow any number of unlocking pushes.
  Step enters executeOpcode with a width-one token and the
  dispatcher charges exactly one operation before the call.

  Checked claims:
  * The active engine reaches the handler with its stack intact.
  * The trace stops at the linked entry, before hashing.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- A width-one read reaches executeOpcode with the live program,
the dispatch frame and the exact record access required to continue. -/
theorem PushReady.readHandler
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
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (bound : d ≤ 1000) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (token, bytes.drop (pos + 1))) :
    ∃ t, ReadPath p (base old) vm (r 27) data bytes pos capacity.toNat ordinal count token
        (bytes.drop (pos + 1)) step t ∧
      ReadLayout p (base old) vm (r 27) data bytes ∧
      PushStack p (dispatchBase old) vm main d 1003 ∧
      Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode t.mem ∧
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode t.mem ∧
      DisjointRead (dispatchBase old) 208 (r 27 + 16) 8 ∧
      (readLE t.mem (r 27 + 16) 8).toNat < (dispatchBase old + 104).toNat ∧
      DisjointRead (dispatchBase old) 208 btcdRV64OpcodesBase (256 * 32) ∧
      PushFields t.mem vm index := by
  obtain ⟨pc, rs, out⟩ := step
  have addr : pc = btcdRV64EngineStepBase := ready.pc
  subst pc
  have tg : rs 27 = r 27 := ready.thread
  have engine := (returnedFrame success).engine
  have layout := ReadLayout.ofParser env images image ctx engine clear free
  have access : ReadLayout p (base old) vm (rs 27) data bytes := by rw [tg]; exact layout
  have space : d < 1003 := by omega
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
  have original := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := original
  have effects := post.2.2.2.2.2.2.2.2.2.2
  have kept := effects.refreshLive ready.kept free engine
  have fields := effects.pushFields ready.fields clear
  have same := kept _ _ image.guard image.apart
  have dispatchRoom' : (readLE t.mem (r 27 + 16) 8).toNat <
      (dispatchBase old + 104).toNat := by
    rw [same]
    exact dispatchRoom ctx.access.layout.write image.room
  exact ⟨t, path, layout, h, (code.after kept).1, (dispatch.after kept).1,
    outside _ _ image.guard image.apart, dispatchRoom',
    outside _ _ image.records ctx.outside.2.2.1, fields⟩

/-- At a represented OP_HASH160 byte in the active script, with a
legal stack depth and charge budget, Step reaches the actual called
handler. No property of the stack contents is required. -/
theorem PushReady.hash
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
    (bound : d ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (byte : bytes[pos] = 169) :
    CheckedArrives p step (AtHash p live m old vm main ra (r 27) data index bytes pos
      capacity.toNat d ordinal count step) := by
  have parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (hashToken, bytes.drop (pos + 1)) := by
    rw [byte]
    rfl
  obtain ⟨t, path, layout, h, method, active, outside, room, records, fields⟩ :=
    ready.readHandler valid success env images image ctx code dispatch clear free frame array
      bound small inside parsed
  have engine := (returnedFrame success).engine
  have next := path
  rw [← pushTop old] at next
  obtain ⟨w, run, call, mem⟩ := next.hash limit
    method code.2.1 active dispatch.2.1 h layout.guard outside (engine.apart image.guard)
    room table records (engine.apart image.records) fields
  exact ⟨w, path.trace.trans run,
    path.atHash ready run call mem env image ctx layout engine clear free frame h array⟩

end BtcLean.Impl.ISA.RV64.Execute
