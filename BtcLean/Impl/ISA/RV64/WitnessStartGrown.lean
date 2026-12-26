import BtcLean.Impl.ISA.RV64.ProgramCalls
import BtcLean.Impl.ISA.RV64.WitnessStartSite

/-!
  # verifyWitnessProgram calls growslice on RV64

  Checked claims:
  * `grown`: the call of growslice for a full list of two scripts returns a new array
    of four rows, and the frame keeps its words.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {G : Ground} {lib : Library} {J : Word → Prop} {f table link : Word} {d : Nat}
  {l : List (Nat × Word)} {r : Nat → Word} {m : Memory} {post : State → Prop}

/-- The call of growslice for a list of two scripts at `table`. -/
theorem grown (b : Body (G.later J m) f d 384 32 [] m 0 l m)
    (code : Loop.RedeemCode (G.later J m) lib) (ret : r 1 = link) (even : link &&& ~~~1 = link)
    (stack : r 2 = f) (thread : r 27 = G.g)
    (args : r 10 = table ∧ r 11 = 3 ∧ r 12 = 2 ∧ r 13 = 1 ∧ r 14 = btcdRV64ByteSliceTypeBase)
    (rows : Span (Seen G.p fun x => G.I x ∨ J x) table 48)
    (avoid : Avoids l 8 40 432 = true) (room : G.H.charge 96 ≤ G.H.room m)
    (next : ∀ u, u.pc = link → u.regs 2 = f → u.regs 27 = G.g → u.regs 11 = 3 → u.regs 12 = 4 →
      Body (G.later J m) f d 384 32 [] m (G.H.charge 96) l u.mem →
      (u.regs 10).toNat % 8 = 0 → Span G.p.readable (u.regs 10) 96 →
      Span G.p.writable (u.regs 10) 96 → (∀ i < 96, ¬G.H.live m (u.regs 10 + word i)) →
      (∀ i < 96, G.H.live u.mem (u.regs 10 + word i)) →
      (∀ i < 48, u.mem (u.regs 10 + word i) = m (table + word i)) → Served G.p lib post u) :
    Served G.p lib post ⟨btcdRV64GrowSliceTrampolineBase, r, m⟩ := by
  obtain ⟨a10, a11, a12, a13, a14⟩ := args
  have fr := b.stage.frame
  refine .block (WitnessKeyHash.hopGrow code.growJump m r fun _ _ => rfl) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, regs, mem⟩
  dsimp only at at1 regs mem
  subst pc m1
  have sp1 : r1 2 = f := (regs 2 (by decide)).trans stack
  have link1 : r1 1 = link := (regs 1 (by decide)).trans ret
  have area : Span G.p.writable (f + word 8) 40 ∧ Span G.p.readable (f + word 8) 40 :=
    ⟨b.low.2.1.field 8 40 (by decide), b.low.1.field 8 40 (by decide)⟩
  refine code.grow.enter ⟨rfl, code.growCode.2.2, by dsimp only; rw [link1]; exact even,
    ⟨(regs 11 (by decide)).trans a11, (regs 12 (by decide)).trans a12,
      (regs 13 (by decide)).trans a13⟩, ⟨(regs 14 (by decide)).trans a14, code.type.2.2⟩,
    code.type.1, ?_, ?_, ?_⟩ room ?_
  · dsimp only
    rw [regs 10 (by decide), a10, sp1]
    exact ⟨rows.mono fun x s => fr.safe x s.2, rows.mono fun _ s => s.1⟩
  · dsimp only
    rw [sp1]
    exact area
  · dsimp only
    rw [regs 10 (by decide), a10, sp1]
    exact fr.apart (rows.mono fun _ s => s.2) (by dsimp only; omega)
  rintro u reply
  have copied := reply.copied
  dsimp only at copied
  rw [regs 10 (by decide), a10] at copied
  have s : GoSpent G.H f [(f + word 8, 40)] (G.H.charge 96) m u.mem := by
    refine ⟨reply.grown, fun x safe off => reply.kept x (by dsimp only; rw [sp1]; exact safe) ?_⟩
    dsimp only
    rw [sp1]
    exact off _ (.head _)
  have c := b.step (o := 8) (n := 40) (rs := []) s avoid (by decide) (by decide)
  rw [Nat.zero_add] at c
  exact next u (reply.pc.trans link1) (reply.stack.trans sp1)
    (reply.thread.trans ((regs 27 (by decide)).trans thread)) reply.size.1 reply.size.2 c
    reply.aligned reply.read reply.write reply.fresh reply.live copied

end BtcLean.Impl.ISA.RV64.WitnessStart
