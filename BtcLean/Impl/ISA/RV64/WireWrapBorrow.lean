import BtcLean.Impl.ISA.RV64.WireLent
import BtcLean.Impl.ISA.RV64.WireWrap
import BtcLean.Impl.ISA.RV64.WireWriters

/-!
  # How WriteTxOut and WriteOutPoint get their buffer on RV64

  A wrapper saves its arguments and tries to receive a buffer from the pool. If
  the pool is empty, it allocates eight bytes.

  Checked claims:
  * Every run from the entry reaches the call of the inner function with a
    buffer that was not in use at the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot}
    {here row link defer callee : Word}
  {text : Array (BitVec 8)} {d : Nat} {msg : List UInt8} {s : State}

/-- The state in which the routine at `S` has the buffer `b`. -/
def Lent (p : Permissions) (H : GoHeap) (S : Spot) (first : Memory) (here row link : Word)
    (msg : List UInt8) (b : Word) (u : State) : Prop :=
  Runs (here + 126) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧ Granted p H b 8 first u.mem ∧
    S.port.parts u.mem = S.port.parts first ∧
    Stand p H layout S [] link first (saved row S.tab S.d link) (H.charge 8) msg u.mem

/-- Every run from the entry gets a buffer. -/
theorem borrow_run (blocks : Blocks here text defer callee) (line : Line p H S 200 msg s.mem)
    (run : Runs here (S.sp + word 160) S.g s) (needs : Writers p lib H d S.I S.start)
    (code : Linked p S.I S.start (here, text)) (deep : d ≤ S.depth) (back : s.regs 1 = link)
    (tab : s.regs 10 = S.tab)
    (sink : s.regs 11 = S.d) (ptr : s.regs 14 = row) (room : H.charge 8 ≤ H.room s.mem) :
    Served p lib (fun u => ∃ b, Lent p H S s.mem here row link msg b u) s := by
  have recv := needs.borrow (btcdRV64SelectRecvBase, btcdRV64SelectRecv) (by simp [borrowTexts])
  have make := needs.borrow (btcdRV64MakeSliceBase, btcdRV64MakeSlice) (by simp [borrowTexts])
  have even : S.sp.toNat % 8 = 0 := line.frame.aligned
  refine Served.block (blocks.enter line.held code run back tab sink ptr) fun t ⟨run, k⟩ => ?_
  have stand := Stand.start (L := layout) line k (by field_mem)
  have same := (line.stores k.writes).2.2.1
  refine Served.block (blocks.ask stand.held code (needs.borrow _ (.tail _ (.head _)))
    run needs.cell)
    fun u ⟨m, k, at_, u10, u11⟩ => ?_
  have same := (stand.steady k).trans same
  have stand := stand.turn k (by field_mem)
  have frame := stand.bench.frame
  have elem := stand.bench.part (d := d) (up := 24) (off := 128) (l := 24) deep (by decide)
    (show 128 + 24 ≤ 200 by decide)
  refine (needs.pool.recv S.I S.start u (at_.enter frame recv deep (show 24 ≤ 200 by decide)
    (blocks.even 90 (by decide))) (u11.trans (by
      rw [at_.mem]
      exact (frame.read (needs.cell.mono fun _ h => h.2)).symm)) ?_
    (by rw [at_.run.stack, at_.mem, u10]; exact elem)).run fun v ⟨back, result, effect⟩ => ?_
  · rw [u10, BitVec.toNat_add]
    change (S.sp.toNat + 128) % 2 ^ 64 % 8 = 0
    omega
  rw [at_.run.stack, at_.mem, u10] at effect
  rw [at_.mem, u10] at result
  have before := stand.bench.effect.grown
  have same := (stand.still (rs := [(128, 24), (8, 16)]) effect (by decide)).trans same
  have stand := stand.quiet (rs := [(128, 24), (8, 16)]) effect (of_decide_eq_true rfl) (by decide)
  have run := at_.back back
  rcases result with none | ⟨some', grant, cap⟩
  · refine Served.block (blocks.miss stand.held code (needs.borrow _ (by simp [borrowTexts]))
      run none)
      fun w ⟨at_, w10, w11, w12⟩ => ?_
    have frame := stand.bench.frame
    refine (needs.pool.make S.I S.start 8 w (at_.enter frame make deep
      (show 32 ≤ 200 by decide) (blocks.even 122 (by decide))) w10
      (by rw [at_.mem]; exact needs.byte.now frame)
      needs.byte.1 w11 w12 (by decide) le_rfl (by
        have := stand.bench.effect.grown.room
        rw [at_.mem]
        omega)).run fun x ⟨back, grant, effect⟩ => ?_
    rw [at_.run.stack, at_.mem] at effect
    rw [at_.mem] at grant
    have grant := grant.earlier stand.bench.effect.grown
    have same := (stand.still (rs := [(8, 24)]) effect (by decide)).trans same
    have stand := stand.quiet (rs := [(8, 24)]) effect (of_decide_eq_true rfl) (by decide)
    refine Served.block (blocks.made stand.held code (at_.back back)) fun y ⟨run, y5, y6, ym⟩ =>
      .done ⟨_, run, y5, y6, ?_, ym ▸ same, ?_⟩
    · rw [ym]
      exact grant
    rw [ym]
    simpa using stand
  refine Served.block (blocks.hit stand.held code run some' (by
    rw [BitVec.add_assoc] at cap
    exact cap)) fun y ⟨run, y5, y6, ym⟩ => .done ⟨_, run, y5, y6, ?_, ym ▸ same, ?_⟩
  · rw [ym]
    exact grant.earlier before
  rw [ym]
  exact stand.weaken (by omega)

end BtcLean.Impl.ISA.RV64.Wire.Wrap
