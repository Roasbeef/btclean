import BtcLean.Impl.ISA.HandlerPhase
import BtcLean.Impl.ISA.RV64.HandlerCall
import BtcLean.Impl.ISA.RV64.HandlerExit
import BtcLean.Impl.ISA.RV64.WitnessStartError
import BtcLean.Impl.ISA.RV64.WitnessStartTools

/-!
  # A place in the code of verifyWitnessProgram on RV64

  Checked claims:
  * `enters`: the function opens its frame and keeps its arguments in it.
  * `Site.fails`: from the start of an error block the function returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- Execution is at the offset `off` of the function. The function has the inputs
of `G` and `J`, it may still write the ranges `own`, and its frame at `f` holds the
words `l`. -/
structure Site (G : Ground) (J : Word → Prop) (f : Word) (d : Nat) (rs own : List (Word × Nat))
    (cost : Nat) (l : List (Nat × Word)) (off : Nat) (t : State) : Prop where
  /-- The place. -/
  pc : t.pc = verify + word off
  /-- The stack pointer. -/
  stack : t.regs 2 = f
  /-- The goroutine. -/
  thread : t.regs 27 = G.g
  /-- The memory. -/
  phase : Phase G J f d 384 32 rs own G.start cost l t.mem

/-- The words that the frame holds from the start on. -/
def kept (link vm wit : Word) (n room : Nat) : List (Nat × Word) :=
  [(0, link), (392, vm), (400, wit), (408, word n), (416, word room)]

/-- The function has returned to `link` with the error word `value`. It changed the
ranges `rs`. -/
def Leaving (G : Ground) (f : Word) (rs : List (Word × Nat)) (cost : Nat) (link : Word)
    (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = f + word 384 ∧ t.regs 27 = G.g ∧
    GoSpent G.H (f + word 384) ((f + word 392, 32) :: rs) cost G.start t.mem

variable {G : Ground} {lib : Library} {J : Word → Prop} {f link wit : Word} {d D cost : Nat}
  {e depth fee n room off : Nat} {rs own : List (Word × Nat)} {l : List (Nat × Word)}
  {r : Nat → Word} {m : Memory} {t : State}

/-- The spans of the frame. -/
theorem Site.spans (h : Site G J f d rs own cost l off t) :
    Span G.p.readable f 432 ∧ Span G.p.writable f 432 ∧ f.toNat % 8 = 0 :=
  (h.phase.body (qs := []) nofun).low

/-- The code is still in place. -/
theorem Site.code (h : Site G J f d rs own cost l off t)
    (code : ∀ J m, (∀ x, G.I x → m x = G.start x) → StartCode (G.later J m) lib e depth fee) :
    StartCode (G.later J t.mem) lib e depth fee := code J t.mem h.phase.same

/-- The function opens its frame. -/
theorem enters (S : Stage G ⟨f + word 384, D, 48⟩ G.start) (deep : 384 + d ≤ D)
    (self : Linked G.p G.I G.start (verify, btcdRV64VerifyWitnessProgram)) (ret : r 1 = link)
    (stack : r 2 = f + word 384)
    (thread : r 27 = G.g) (args : r 10 = G.vm ∧ r 11 = wit ∧ r 12 = word n ∧ r 13 = word room)
    (mine : ∀ q ∈ own, q ∈ rs ∧ GoOwned G.p G.H ⟨f + word 384, D, 48⟩ G.I q.1 q.2 G.start)
    (apart : own.Pairwise Apart ∧ ∀ q ∈ own, ∀ x, Hits q x → Outside (home G) x) :
    CheckedArrives G.p ⟨verify, r, G.start⟩ fun t =>
      Site G (fun _ => False) f d rs own 0 (kept link G.vm wit n room) 52 t ∧
        t.regs 10 = G.vm ∧ t.regs 11 = wit ∧ t.regs 12 = word n := by
  obtain ⟨a10, a11, a12, a13⟩ := args
  have low := S.under (size := 384) (by omega) rfl
  have bound := S.frame.bound
  dsimp only at bound
  refine (opened self.1 self.2.2 stack (by
    rw [thread]
    exact ⟨S.frame.guard.1, S.frame.guard.2.1⟩) (by
    rw [thread]
    change _ < (f + word 384).toNat
    omega) low.2.1 low.2.2).next fun ⟨_, r1, m1⟩ ⟨pc, sp, g, b10, b11, b12, mem⟩ => ?_
  dsimp only at pc sp g b10 b11 b12 mem
  subst pc mem
  rw [ret, a10, a13, a12, a11]
  have b : Body G f d 384 32 [] G.start 0 (kept link G.vm wit n room)
      (puts G.start f [(0, 8, link), (0, 8, link), (392, 8, G.vm), (416, 8, word room),
        (408, 8, word n), (400, 8, wit)]) :=
    .enter S (by decide) deep rfl nofun rfl rfl
  refine ⟨_, .refl, ⟨rfl, sp, g.trans thread, .start b nofun (fun q mem => ?_) (fun q mem =>
    ⟨(mine q mem).1, fun x hit => ?_⟩) apart⟩, b10.trans a10,
    b11.trans a11, b12.trans a12⟩
  swap
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    refine b.spent.kept _ ((mine q mem).2.safe.2 i lt) fun a one => ?_
    obtain rfl := List.mem_singleton.mp one
    have := S.frame.held.off_high (off := 8) (n := 32) ((mine q mem).2.off.2 i lt)
      (show 8 + 32 ≤ 48 by decide)
    rwa [show f + word 384 + word 8 = f + word 392 from BitVec.add_assoc _ _ _] at this
  have c := ((mine q mem).2.callee S.frame (k := 384) (d := d) (top := 432) (by dsimp only; omega)
    (by dsimp only; omega)).after b.spent.grown
  rwa [show StackArea.callee ⟨f + word 384, D, 48⟩ 384 d 432 = ⟨f, d, 432⟩ from
    congrArg (fun b => (⟨b, d, 432⟩ : StackArea)) (BitVec.add_sub_cancel _ _)] at c

/-- An error block makes an error, and the function returns it. -/
theorem Site.fails (h : Site G J f d rs own cost l off t)
    (at_ : off ∈ [310, 620, 862, 914, 968, 1622, 1508])
    (code : StartCode (G.later J t.mem) lib e depth fee)
    (known : (0, link) ∈ l) (even : link &&& ~~~1 = link)
    (avoid : Avoids l 8 16 432 = true) (clear : ∀ r ∈ l, r.1 + 8 ≤ 360 ∨ 384 ≤ r.1)
    (rich : G.H.charge 24 ≤ G.H.room t.mem) :
    Served G.p lib (fun u => Leaving G f rs (cost + G.H.charge 24) link u ∧ u.regs 10 ≠ 0) t := by
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := h
  dsimp only at pc stack thread P code rich
  subst pc
  have b := P.body (qs := []) nofun
  have E := ending (p := G.p) code.self.1
  refine Body.refuse (G := G.later J m) b (base := verify) (off := 360) (exits := exits)
    (link := link) code.redeem.parse.errors.box stack thread
    (E.refuse at_ code.self.2.2 stack b.low.2.1 b.low.2.2) (by decide) (by decide) (by decide)
    (by decide) (by decide) avoid clear (by rw [Nat.zero_add]; exact rich)
    (fun e mem q heap sp g c => E.refused mem (c.stage.frame.mapped code.self.2.1 code.self.2.2)
      sp (by
        have := c.words _ known
        rwa [show f + word 0 = f from BitVec.add_zero _] at this) even c.low.1 c.low.2.2)
    fun u pc sp g c bad => .done ⟨⟨pc, sp, g, ?_⟩, bad⟩
  rw [← Nat.zero_add (G.H.charge 24)]
  exact P.spent.trans (c.spent.wider (fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .head _) le_rfl)

end BtcLean.Impl.ISA.RV64.WitnessStart
