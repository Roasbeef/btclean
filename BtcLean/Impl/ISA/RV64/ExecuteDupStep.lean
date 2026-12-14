import BtcLean.Impl.ISA.RV64.ExecuteDupKept

/-!
  # A live RV64 Step for OP_DUP

  Neither the script position nor the opcode index determines the
  prior stack depth. The original item may come from another script.

  Checked claims:
  * A successful read of OP_DUP at any legal positive depth below the
    operation limit makes one additional copy and charges precisely once.
  * Both slice headers refer to the same protected data and retain
    their capacity, and all prior slots survive.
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

variable {source : Word} {start size : Nat}

/-- The checked duplicate also preserves all disjoint memory reads. -/
theorem PushReady.dupHolding
    (ready : PushReady live m old vm main ra (r 27) data index bytes pos capacity.toNat
      (d + 1) ordinal count step)
    (item : PushItem p live m old main source d start size next step.mem)
    (valid : index = 0 ∨ index = 1)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (helper : Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess p btcdRV64DupNBase btcdRV64DupN.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (enoughStack : (readLE m (r 27 + 16) 8).toNat <
      (dupBase (dispatchBase old) + 128).toNat)
    (bound : d + 1 ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (op : token.opcode = 118) :
    CheckedArrives p step (fun w =>
      PushAfter live m old vm main ra (r 27) data index bytes (pos + token.byteSize)
        capacity.toNat (d + 2) ordinal (count + 1) w ∧
      PushItem p live m old main source d start size next w.mem ∧
      PushItem p live m old main source (d + 1) start size next w.mem ∧
      PriorSlots main (d + 1) step.mem w.mem ∧ PushControl vm step.mem w.mem ∧
      DupKept old vm main (d + 1) step.mem w.mem) := by
  obtain ⟨pc, rs, out⟩ := step
  have addr : pc = btcdRV64EngineStepBase := ready.pc
  subst pc
  have tg : rs 27 = r 27 := ready.thread
  have engine := (returnedFrame success).engine
  have items := success.2.2.2.2.2.2.2.1
  have layout := ReadLayout.ofParser env images image ctx engine clear free
  have access : ReadLayout p (base old) vm (rs 27) data bytes := by rw [tg]; exact layout
  have space : d + 1 < 1003 := by omega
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
  have before := path.trace
  have original := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := original
  have effects := post.2.2.2.2.2.2.2.2.2.2
  have kept := effects.refreshLive ready.kept free engine
  have calls := effects.refreshCalls ready.calls (separate clear).1
  have fields := effects.pushFields ready.fields clear
  have head := effects.header layout (slots := 1003) ready.header
  have oldSlots := effects.keepSlots h array
  have prior := item.keep oldSlots (by omega) kept
  have same := kept _ _ image.guard image.apart
  have dispatchRoom' : (readLE t.mem (r 27 + 16) 8).toNat <
      (dispatchBase old + 104).toNat := by
    rw [same]
    exact dispatchRoom ctx.access.layout.write image.room
  rw [← pushTop old] at path
  obtain ⟨w, run, done⟩ := path.dup op bound limit
    (code.after kept).1 code.2.1 (dispatch.after kept).1 dispatch.2.1
    (helper.after kept).1 helper.2.1 h deep layout.guard
    (outside _ _ image.guard image.apart) (engine.apart image.guard)
    dispatchRoom' (by rw [same]; exact enoughStack) table
    (outside _ _ image.records ctx.outside.2.2.1) (engine.apart image.records)
    fields head prior.1
  obtain ⟨state, first, second, slots, control⟩ :=
    done.after post calls fields head prior kept free env image ctx engine clear
      items frame h deep extra array
  refine ⟨w, before.trans run, state, first, second, ?_,
    (effects.keepControl clear).trans control, done.keep effects⟩
  intro i hi off fits
  exact (slots i hi off fits).trans (oldSlots i (by omega) off fits)

/-- At any represented OP_DUP position with a live top, Step reads
the byte and returns to the depth check with two identical items.
The depth check itself is still pending, including at depth 1,001. -/
theorem PushReady.dup
    (ready : PushReady live m old vm main ra (r 27) data index bytes pos capacity.toNat
      (d + 1) ordinal count step)
    (item : PushItem p live m old main source d start size next step.mem)
    (valid : index = 0 ∨ index = 1)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (helper : Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess p btcdRV64DupNBase btcdRV64DupN.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (enoughStack : (readLE m (r 27 + 16) 8).toNat <
      (dupBase (dispatchBase old) + 128).toNat)
    (bound : d + 1 ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (op : token.opcode = 118) :
    CheckedArrives p step (fun w =>
      PushAfter live m old vm main ra (r 27) data index bytes (pos + token.byteSize)
        capacity.toNat (d + 2) ordinal (count + 1) w ∧
      PushItem p live m old main source d start size next w.mem ∧
      PushItem p live m old main source (d + 1) start size next w.mem ∧
      PriorSlots main (d + 1) step.mem w.mem ∧ PushControl vm step.mem w.mem) := by
  obtain ⟨w, path, state, first, second, slots, control, _⟩ :=
    ready.dupHolding item valid success env images image ctx code dispatch helper table clear
      free frame array deep extra enoughStack bound limit small inside parsed op
  exact ⟨w, path, state, first, second, slots, control⟩

end BtcLean.Impl.ISA.RV64.Execute
