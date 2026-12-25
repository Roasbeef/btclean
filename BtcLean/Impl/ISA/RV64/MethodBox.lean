import BtcLean.Impl.ISA.RV64.MethodErrorNeeds
import BtcLean.Impl.ISA.RV64.MethodNewError

/-!
  # A routine on RV64 that turns an error into an object

  Checked claims:
  * The runtime turns an error in the frame into a new object, and the frame
    keeps its known words.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret code ptr len : Word} {depth cost off : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {u : State} {post : State → Prop}

/-- The routine converts a script error of its frame at the state `u` and
continues with the new object. -/
theorem Stage.box (needs : ErrorNeeds p lib H I start)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64ConvTTrampolineBase ret sp g m u) (even : ret &&& ~~~1 = ret)
    (tag : u.regs 10 = btcdRV64ScriptErrorTypeBase) (place : u.regs 11 = sp + word off)
    (inside : off + 24 ≤ L.top ∧ off % 8 = 0) (error : ErrorAt m (sp + word off) code ptr len)
    (room : cost + H.charge 24 ≤ H.room first) (avoid : Avoid l [(8, 16)] L.top)
    (fits : 24 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Stage p H L rs sp g depth I start first l (cost + H.charge 24) t.mem →
      NewError p H (t.regs 10) code ptr len first t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.kept.frame
  have same : CheckedArrives p u fun t => Enters btcdRV64ConvTBase ret sp g m t ∧
      ∀ i, i ≠ 31 → t.regs i = u.regs i := by
    have ex := needs.boxJump.1
    have text := needs.boxJump.now frame
    rw [← at_.mem] at text
    dsimp only at text ex
    refine from_pc at_.run.pc ?_
    rv_block text
    exact ⟨_, .refl, ⟨⟨rfl, at_.run.stack, at_.run.thread⟩, at_.link, at_.mem⟩,
      fun i ne => by simp [Btcd.RiscV.put, ne]⟩
  refine .block same fun v ⟨at_, regs⟩ => ?_
  have place' := (regs 11 (by decide)).trans place
  have value : (v.regs 11).toNat % 8 = 0 ∧ Span p.readable (v.regs 11) 24 := by
    rw [place']
    exact ⟨b.kept.lined off 8 (by omega) inside.2 (by decide) (by decide),
      frame.held.high frame.held.read inside.1⟩
  refine needs.boxes.enter {
      pc := at_.run.pc
      loaded := by rw [at_.mem]; exact needs.box.now frame
      even := by rw [at_.link]; exact even
      type := ⟨(regs 10 (by decide)).trans tag, by rw [at_.mem]; exact needs.type.now frame⟩
      read := needs.type.1
      value } (by
    rw [at_.run.stack]
    exact (Nat.le_add_right _ _).trans frame.held.deep) (by
    have := b.effect.grown.room
    rw [at_.mem]
    omega) fun t pc reply => ?_
  have spent : GoSpent H sp ([] ++ [(sp + word 8, 16)]) (H.charge 24) m t.mem := by
    have grown := reply.grown
    have kept := reply.kept
    rw [at_.mem] at grown kept
    rw [at_.run.stack] at kept
    exact ⟨grown, fun x safe away => kept x safe (away _ (.head _))⟩
  have copied (k : Nat) (small : k + 8 ≤ 24) :
      readLE t.mem (t.regs 10 + word k) 8 = readLE m (sp + word off + word k) 8 := by
    have eq := read_copied reply.copied small
    rwa [place', at_.mem] at eq
  refine next t ⟨pc.trans at_.link, reply.stack.trans at_.run.stack,
    reply.thread.trans at_.run.thread⟩ (b.change spent nofun nofun avoid fits) {
      read := reply.read
      free := fun i hi old => reply.fresh i hi (by
        rw [at_.mem]
        exact b.effect.grown.live _ old)
      live := reply.live
      error := ⟨?_, (copied 8 (by decide)).trans error.2.1,
        (copied 16 (by decide)).trans error.2.2⟩ }
  have one := copied 0 (by decide)
  rw [show ∀ a : Word, a + word 0 = a from BitVec.add_zero,
    show ∀ a : Word, a + word 0 = a from BitVec.add_zero] at one
  exact one.trans error.1

end BtcLean.Impl.ISA.RV64.Method
