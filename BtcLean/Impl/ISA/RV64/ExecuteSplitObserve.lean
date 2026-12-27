import BtcLean.Impl.ISA.RV64.ExecuteSplitCondition

/-!
  # Reading the top of a two-item stack on RV64

  Checked claims:
  * The top slice can refer to either script.
  * PopBool returns its Bitcoin Boolean and reduces the depth to one.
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
  {bytes rest pk : List UInt8} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- The final test reads the actual top slice, even when its source
is the unlocking script. PopBool leaves one stack item. -/
theorem SplitCondition.observeAt
    (req : SplitCondition p live m old vm main ra (r 27) script sigCap data cap token next t)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (image : ParserImage p live m old (r 27))
    (context : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (pos : 0 < next.data.length) :
    CheckedArrives p t (PoppedStack t.mem (base old) vm (r 27) 1
      (Script.castToBool next.data)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, receiver, last, state⟩ := req
  dsimp only at addr dest top thread receiver last state
  subst pc
  have ctx := frameAccess image context
  have kept := state.kept
  have item := state.second
  have view := item.2.2 pos
  let d := 1
  have fits : d + 1 ≤ 1000 := by decide
  have slot := ((pushStackOfReturn (.of h) env context free clear frame array).atDepth
    (show d < 1003 by omega)).slot
  have high : DisjointRead (base old) 296 (StackPush.slot main d) 24 := by
    rw [← pushTop]
    exact (array.storeField 176 296 (by decide)).field (24 * d) 24 (by omega)
  have engine := (returnedFrame h).engine
  have items := h.2.2.2.2.2.2.2.1
  have check := reuse free (images.check.after kept)
  have pop := reuse free (images.pop.after kept)
  have nip := reuse free (images.nip.after kept)
  have layout := ctx.access.layout
  have write := region layout.write env.write
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have room : (readLE out (r 27 + 16) 8).toNat < (base old).toNat := by
    rw [kept _ _ ctx.guard ctx.apart]
    exact (enough layout.write env.write ctx.room).2.2
  have header : SliceAt out (vm + 288) main (word (d + 1)) 1003 := state.header
  have count : readLE out (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨u, path, arg⟩ :=
    toPopTop (by omega) check.1 check.2.1 check.2.2.2 write align top
      (by rw [thread]; exact ctx.access.guard) (by rw [thread]; exact room)
      engine.1.2.1 engine.2.2.1 (separate clear).1 receiver last dest state.plain state.clean count
  rw [thread] at arg
  obtain ⟨_, v, run, _, ret, result⟩ :=
    arg.stackTop (by omega) pop.1 pop.2.1 pop.2.2.2 nip.1 nip.2.1 nip.2.2.2 write read align
      ctx.access.guard (separate (free _ _ ctx.guard ctx.apart)).1 room
      engine.1.2.1 engine.2.2.1 engine.2.1
      (items.1.2.1.field (24 * d) 24 (by omega)) slot.2.1
      (separate clear).1 high header item.1 view.access
      (separate (free _ _ view.backing view.outside)).1 (engine.apart view.backing)
      view.limit item.2.1
  exact ⟨v, path.trans (run.tail ret), result⟩

/-- The final condition test consumes the locking payload,
returning its Boolean value and leaving one stack item. -/
theorem SplitCondition.observe
    (req : SplitCondition p live m old vm main ra (r 27) script sigCap (r 10) (r 12) token next t)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (image : ParserImage p live m old (r 27))
    (context : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (pos : 0 < next.data.length) :
    CheckedArrives p t (PoppedStack t.mem (base old) vm (r 27) 1
      (Script.castToBool next.data)) :=
  req.observeAt h env images image context clear free frame array pos

end BtcLean.Impl.ISA.RV64.Execute
