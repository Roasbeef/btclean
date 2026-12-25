import BtcLean.Impl.ISA.X86.LoopFirst
import BtcLean.Impl.ISA.X86.LoopMiddle
import BtcLean.Impl.ISA.X86.PayToHashWrong

/-!
  # A redeem script that does not parse on x86-64

  Checked claims:
  * If the redeem script does not parse, then the loop returns the error of
    checkScriptParses. No opcode of the redeem script runs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View movedWords texts)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link q : Word} {o : Nat → Word}
  {rest : List Item} {x : Item} {v : View} {cost d e fee : Nat} {s u : State}

/-- Step returns the error of checkScriptParses. -/
theorem Middle.refuses
    (M : Middle j w (btcdAMD64ExecuteLoopBase + word 31) o q (x :: rest) v cost m u.mem)
    (N : TurnCode j lib d) (image : ∀ I m, j.extra I m → PayToHash.Image j.p I m)
    (deep : 352 + d ≤ j.need) (wrong : ¬Spend.Parses x.bytes)
    (pay : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ fee) (rich : fee ≤ j.H.room u.mem)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) (start : s.mem = m)
    (run : Runs (btcdAMD64EngineStepBase + word 655) (w.a.sp - word 248) w.g u)
    (r0 : u.regs 0 = 0) : Served j.p lib (Broke j w link s) u := by
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have image := image _ _ h.extra
  have user := image.user
  have errors := N.error _ _ h.extra
  have parser := image.code (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses)
    (by simp [texts])
  have next := image.code (btcdAMD64NextBase, btcdAMD64Next) (by simp [texts])
  have r := M.redeem
  have few : rest.length < 1000 := M.saved.stack.2.1
  have F : PayToHash.Tail.Held turnLayout j.pl.vm
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) o) := held_turn
  refine .block (PayToHash.Tail.fetch (rs := movedWords j.pl.vm) F ⟨M.kept, .refl⟩ M.engine
    (N.code _ _ h.extra).step user (by omega) run r0 (n := rest.length)
    ⟨(M.engine.holds (264, 8, v.saved.1) (by simp)).symm.trans M.saved.first,
      (M.engine.holds (272, 8, v.saved.2.1) (by simp)).symm.trans M.saved.stack.1⟩ (by omega)
    (PayToHash.part_source r.copy (24 * rest.length) 24 (by omega)) r.header)
    fun t ⟨m1, c, e, at_, t0, t3, t1, t7⟩ => ?_
  have inner : 8 + (352 + d) ≤ w.a.depth - 248 := by omega
  have tall : 24 ≤ 8 + turnLayout.top := by decide
  have away := (c.far r.script r.apart).1
  have within := (c.turn (c.kept.entered at_ (by omega))).string r.script r.apart r.stored
  have room1 := c.effect.grown.room
  have room2 := (c.kept.entered at_ (by omega)).effect.grown.room
  refine (PayToHash.parse_wrong errors (at_.enter c.kept.frame parser inner tall (by decide)) next
    parser user image.opcodes le_rfl t0 t1 r.small (by rw [t7]; exact r.room)
    (t3 ▸ c.kept.passes at_ inner tall away) (t3 ▸ within) wrong pay (by omega)).bind
    fun z ⟨back, bad, effect⟩ => ?_
  change Served j.p lib _ z
  have k := c.kept.called at_ (by omega) effect (F.busy (by decide)) (F.under (by decide))
  have M1 := M.went (((c.turn k).forget fun _ mem => by simp [PayToHash.Tail.redeemed, mem]).widen
    fun _ mem => List.mem_append_left _ mem) (e.kept k) rfl
  exact M1.breaks N top canonical hold start (.inr rfl) (at_.back back) bad

end BtcLean.Impl.ISA.X86.Loop
