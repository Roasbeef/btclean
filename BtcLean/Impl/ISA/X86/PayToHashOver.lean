import BtcLean.Impl.ISA.X86.PayToHashReturn
import BtcLean.Impl.ISA.X86.PayToHashThird

/-!
  # The end of a P2SH spend in Execute on x86-64

  Checked claims:
  * After the last opcode of the redeem script, Execute returns nil if the
    Boolean on top of the stack is true, and an error otherwise.
  * If the locking script leaves false, Execute returns an error.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g vm main bp ra ptr cap : Word} {depth d fee n k i cost : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {v : View} {rs : List (Word × Nat)}
  {bit : Bool}

/-- The result of Execute at its return: nil or the error of the package. -/
def Ends (bp ra sp g : Word) (bit : Bool) (t : State) : Prop :=
  Runs ra (sp + word 312) g t ∧ t.regs 5 = bp ∧
    t.regs 0 = if bit then 0 else btcdAMD64ErrorITabBase

/-- The base of the loop's frame and the final stack pointer. -/
theorem above (sp : Word) : sp + word 256 + word 56 = sp + word 312 := by
  rw [BitVec.add_assoc]
  rfl

/-- The error between two scripts reaches the caller of Execute. -/
theorem refused_run (image : Image p I start)
    (h : Kept p H layout sp g depth I start s.mem (links sp vm bp ra) 0 s.mem)
    (canonical : ra.toNat < 2 ^ 47) (run : Runs (here + 655) sp g s)
    (r0 : s.regs 0 = btcdAMD64ErrorITabBase) :
    CheckedArrives p s (Ends bp ra sp g false) := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have loop := image.code (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop) (by simp [texts])
  have execute := image.code (btcdAMD64ExecuteBase, btcdAMD64Execute) (by simp [texts])
  have high := rise h
  refine arrives_bind (refuse h code user run (by rw [r0]; decide)) fun t ⟨run, t3, mem⟩ => ?_
  rw [r0] at t3
  rw [← mem] at high
  refine arrives_bind (abort high loop user run (by rw [t3]; decide)) fun u ⟨run, u0, mem⟩ => ?_
  rw [← mem] at high
  refine arrives_mono (quit high execute user canonical run) fun w ⟨run, w0, w5, _⟩ => ?_
  exact ⟨above sp ▸ run, w5, w0.trans (u0.trans t3)⟩

/-- The redeem script has ended. -/
theorem third_run (image : Image p I start) (calls : Calls p lib H d fee)
    (f : Kept p H layout sp g depth I start s.mem (links sp vm bp ra) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (canonical : ra.toNat < 2 ^ 47)
    (deep : 128 + d ≤ depth) (run : Runs (here + 331) sp g s) (r0 : s.regs 0 = 0)
    (last : v.script.2.1 = word i ∧ v.offset = word i) (index : v.index = 2)
    (list : v.count = word 3) (clean : v.flags.getLsbD 5 = false)
    (plain : v.program = 0)
    (items : v.items = n + 1) (few : n < 1000)
    (top : ItemAt p H ⟨sp, depth, layout.top⟩ vm s.mem (main + word (24 * n)) ptr cap
      (Bool.item bit)) (far : Clear (movedWords vm) ptr (Bool.item bit).length)
    (heap : H.charge 24 + H.charge 24 ≤ H.room s.mem) :
    Served p lib (Ends bp ra sp g bit) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have loop := image.code (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop) (by simp [texts])
  have execute := image.code (btcdAMD64ExecuteBase, btcdAMD64Execute) (by simp [texts])
  have check := image.code (Check.here, btcdAMD64CheckErrorCondition) (by simp [texts])
  have b : Stage p H layout (movedWords vm) sp g depth I start s.mem (links sp vm bp ra) 0 s.mem :=
    ⟨f, .refl⟩
  refine (close_run held_links image calls b e (fun _ mem => mem) (by omega) run r0 (by omega) last
      (by omega)).bind
    fun t ⟨run, b, e⟩ => ?_
  change Served p lib _ t
  refine .block (finish held_links b.rebase e (fun _ mem => mem) code user run index plain) fun u
      ⟨run, u2, c, e⟩ => ?_
  refine .block (Tail.last c e (fun _ mem => mem) code user run u2 (n := 3) rfl list (by decide))
    fun w ⟨run, c, e⟩ => ?_
  have b := b.join c
  have slot : Clear (movedWords vm) (main + word (24 * n)) 24 :=
    moved_clear (e.apart.flip.field (24 * n) 24 (by omega))
  have top := top.past b slot far
  have top : ItemAt p H ⟨sp + word 256, depth + 256, outer.top⟩ vm w.mem (main + word (24 * n))
      ptr cap (Bool.item bit) :=
    { top with
      place := raise_source b.kept.frame (k := 256) (show 256 < layout.top by decide) top.place
      source := raise_source b.kept.frame (k := 256) (show 256 < layout.top by decide) top.source }
  have high := rise b.kept
  have e := rise_engine e b.kept.frame
  have left := b.effect.grown.room
  refine .block (leave b.kept code user run) fun x ⟨run, x0, x3, mem⟩ => ?_
  rw [← mem] at high e top left
  refine .block (ask high loop user (by omega) run x0 x3) fun y ⟨at_, y0, y3⟩ => ?_
  have inner : 8 + (224 + d) ≤ depth + 256 := by omega
  have tall : 24 ≤ 8 + outer.top := by decide
  have now := (at_.hidden high.frame (by omega)).grown.room
  have inside := e.enter high at_ inner tall
  refine (check_run (main := main) (n := n) (final := true) (cap := 1003) (at_.enter high.frame
    check inner tall (by decide)) calls image le_rfl y0 y3 {
      engine := inside.whole
      taproot := field% inside 424 8 (0)
      witness := (field% inside 392 8 (v.program)).trans plain
      over := by
        rw [(field% inside 136 8 (v.count)).trans list, field% inside 152 8 (3)]
        decide
      clean := by
        simpa using (congrArg (·.getLsbD 5) (inside.holds (0, 4, v.flags) (.head _))).trans clean
      count := (field% inside 296 8 (word v.items)).trans (by rw [items])
      small := by omega }
    (inside.items (by field_mem) (by field_mem) (by omega))
    (top.enter high at_ inner tall) (by omega)).bind fun u ⟨back, u0, count, effect⟩ => ?_
  have ⟨_, c⟩ := (show Stage p H outer (movedWords vm) (sp + word 256) g (depth + 256) I start x.mem
    (saves (sp + word 256) vm bp ra) 0 x.mem from ⟨high, .refl⟩).settle at_ (by omega) effect
    (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨(vm + 296, 8), by simp, .refl _⟩)
    (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact e.part 296 8 (by decide)) (of_decide_eq_true rfl) (by decide)
  change Served p lib _ u
  refine .block (unwind c.kept loop user (at_.back back)) fun z ⟨run, z0, mem⟩ => ?_
  have k := c.kept
  rw [← mem] at k
  refine .block (quit k execute user canonical run) fun o ⟨run, o0, o5, _⟩ => ?_
  exact .done ⟨above sp ▸ run, o5, o0.trans (z0.trans u0)⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
