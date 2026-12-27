import BtcLean.Impl.ISA.RV64.ExecuteToPopTop

/-!
  # The RV64 condition check on a data push sequence.

  The top slice is retrieved by its true array index. Its
  payload starts inside the final encoding in the original
  script and the engine's CLEANSTACK bit remains clear.

  Checked claims:
  * The linked pop exposes the independent Script Boolean.
  * The remaining depth is exactly one less than the token count.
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

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

/-- For a nonempty sequence the condition check pops the last
item and receives the Boolean of its bytes, with a nil error. -/
theorem PushCondition.observe
    (req : PushCondition p live m old vm main ra (r 27) (r 10) (r 12).toNat tokens t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (image : ParserImage p live m old (r 27))
    (context : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (seq : Spend.PushSequence bytes tokens) (nonempty : 0 < bytes.length)
    (bound : tokens.length ≤ 1000) :
    CheckedArrives p t (PoppedStack t.mem (base old) vm (r 27) (tokens.length - 1)
      (Spend.pushTruth tokens)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, receiver, last, state⟩ := req
  dsimp only at addr dest top thread receiver last state
  subst pc
  have ctx := frameAccess image context
  have kept := state.kept
  obtain ⟨token, _, pos, _, truth, item⟩ := state.items.last seq nonempty
  have view := item.2.2 pos
  have nz := List.length_pos_of_ne_nil (mt seq.nil_iff.mpr (List.ne_nil_of_length_pos nonempty))
  let d := tokens.length - 1
  have depth : d + 1 = tokens.length := Nat.sub_add_cancel nz
  have fits : d + 1 ≤ 1000 := by omega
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
  have header : SliceAt out (vm + 288) main (word (d + 1)) 1003 := depth.symm ▸ state.header
  have count : readLE out (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨u, path, arg⟩ :=
    toPopTop (Nat.lt_of_le_of_lt fits (by decide)) check.1 check.2.1 check.2.2.2 write align top
      (by rw [thread]; exact ctx.access.guard) (by rw [thread]; exact room)
      engine.1.2.1 engine.2.2.1 (separate clear).1 receiver last dest state.plain state.clean count
  rw [thread] at arg
  obtain ⟨_, v, run, _, ret, result⟩ :=
    arg.stackTop (fits.trans (by decide)) pop.1 pop.2.1 pop.2.2.2 nip.1 nip.2.1 nip.2.2.2 write read
    align
      ctx.access.guard (separate (free _ _ ctx.guard ctx.apart)).1 room
      engine.1.2.1 engine.2.2.1 engine.2.1
      (items.1.2.1.field (24 * d) 24 (by omega)) slot.2.1
      (separate clear).1 high header item.1 view.access
      (separate (free _ _ view.backing view.outside)).1 (engine.apart view.backing)
      view.limit item.2.1
  rw [truth]
  exact ⟨v, path.trans (run.tail ret), result⟩

end BtcLean.Impl.ISA.RV64.Execute
