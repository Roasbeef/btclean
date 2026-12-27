import BtcLean.Impl.ISA.RV64.Chain.CalculateSequenceLocks
import BtcLean.Impl.ISA.RV64.Chain.LockTimes

/-!
  # The relative lock time check in Core on RV64

  `SequenceLocks` computes the two locks of a transaction and compares them
  with the height of the block and the median time past of its parent. The
  compiler inlined `EvaluateSequenceLocks` and the median.

  Checked claims:
  * `leads_sequenceLocks`: the function returns the result of `sequenceLocks`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide LockSort LockTimes

variable {p : Permissions} {lib : Library} {cell b : Word} {m : Memory} {r : Nat → Word}
  {tx : Tx} {hs : List Nat} {e : Word × BlockHeader} {rest : Branch} {enforce : Bool}

/-- The frame behind the prologue. -/
private structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (a : Word) (u : Nat → Word) (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 208#64
  u19 : u 19 = a
  u21 : u 21 = cell
  kept : Keeps [3, 4, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  sg : readLE heap (r 2 - 104#64) 8 = readLE heap cell 8

/-- The function has returned the result. -/
private abbrev Checked (r : Nat → Word) (m : Memory) (b : Word) (n : Nat) (ok : Bool) :
    State → Prop :=
  Returned ⟨coreRV64SequenceLocksBase, r, m⟩ [(r 2 - 4688#64, 4688), (b, 4 * n)] fun q _ =>
    q 10 = if ok then 1#64 else 0#64

set_option maxRecDepth 65536 in
/-- The code behind the prologue. -/
private theorem call {u : Nat → Word} {heap : Memory} (host : Host p lib cell heap)
    (code : Linked p CoreConnectRV64.image heap) (index : Linked p CoreHeaderRV64.image heap)
    (moves : lib.Covers (moveLibrary p)) (inverses : Inverses p heap)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (object : TxAt p (r 10) tx heap) (flags : r 11 &&& 1#64 = if enforce then 1#64 else 0#64)
    (table : HeightTable p (r 12) b hs heap)
    (tableStack : Apart (r 2 - 4688#64, 4688) (r 12, 16))
    (heightsStack : Apart (r 2 - 4688#64, 4688) (b, 4 * hs.length))
    (same : hs.length = tx.body.inputs.val.length) (chain : BranchAt p (e :: rest) m)
    (still : Frozen p m heap) (some : rest ≠ []) (low : ∀ h ∈ hs, h ≤ rest.length)
    (small : rest.length + 2 ^ 16 ≤ 2 ^ 31)
    (changes : Changes [(r 2 - 4688#64, 4688), (b, 4 * hs.length)] m heap)
    (frame : Frame p lib cell r m e.1 u heap) (u1 : u 1 = coreRV64SequenceLocksBase + 48#64)
    (u10 : u 10 = r 10) (u11 : u 11 = r 11) (u12 : u 12 = r 12) (u13 : u 13 = e.1) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase, u, heap⟩ (Checked r m b hs.length
      (sequenceLocks enforce tx.body hs rest.length rest.headers)) := by
  obtain ⟨u2, u19, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg⟩ := frame
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have keep := host.keep
  have own := table.own
  have above := chain.frozen still
  have tableStack' : Apart (r 2 - 208#64 - 4480#64, 4480) (r 12, 16) := by region
  have heightsStack' : Apart (r 2 - 208#64 - 4480#64, 4480) (b, 4 * hs.length) := by region
  rv_call leads_calculateSequenceLocks (tx := tx) (enforce := enforce) (e := e) (rest := rest)
    host code index with q heap' changes' ⟨v10, v11, fits⟩
  rename_i saved
  replace saved : Keeps CoreSha.saved q u := saved
  rw [SequenceLoop.touched, u2] at changes'
  have changes := changes_call changes changes' (parts_cons (by region) (.head _)
    (parts_cons Part.refl (.tail _ (.head _)) parts_nil))
  unfold sequenceLocks
  generalize calculateSequenceLocks enforce tx.body hs
    (ancestorMedianTimePast rest.length rest.headers) = l at v10 v11 fits ⊢
  have first : ((q 10).setWidth 32).signExtend 64 = BitVec.ofInt 64 l.1 := by
    have := fits.height
    rw [v10, ← half_ofInt, signed_ofInt (by omega) (by omega)]
  obtain ⟨shown, fixed⟩ := chain.1.links
  have previous := chain.1.previous
  have level := chain.1.height
  have live := above.2.live host some
  have code' := code .sequenceLocks
  rv_run code' 80
  rw [ite_eq_right live]
  rv_run code' 80
  obtain ⟨f, below, eq⟩ : ∃ f below, rest = f :: below := by
    cases rest with
    | nil => exact absurd rfl some
    | cons f below => exact ⟨f, below, rfl⟩
  have parent := chain.2
  have links := chain.1.links
  have height := chain.1.small
  refine LockTimes.gather (cell := cell) (j := 10) (es := rest) (g := rest.length) (l := l)
    (a := e.1) (e := f) (rest := below) stack own eq (by decide)
    (sorting moves link stack ?_ (slots_stamp _ rfl)) ?_ (by rwa [eq] at parent) ?_ ?_
  · rw [eq, List.length_cons]
    omega
  · constructor
    case times => intro j le lt; omega
    case u8 =>
      simp only [↓readPut, subLiteral, BitVec.add_assoc]
      exact congrArg (r 2 + ·) (by decide)
    case u18 =>
      simp only [↓readPut]
      exact first
    all_goals rv_fact
  all_goals rv_fact
  rw [eq]
  rfl

set_option maxRecDepth 65536 in
/-- `SequenceLocks` for the transaction at A0, the flags in A1, the heights of
its coins at A2 and the block at A3 returns one if the block is above the
relative locks. -/
theorem leads_sequenceLocks (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (index : Linked p CoreHeaderRV64.image m) (moves : lib.Covers (moveLibrary p))
    (inverses : Inverses p m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688)) (object : TxAt p (r 10) tx m)
    (flags : r 11 &&& 1#64 = if enforce then 1#64 else 0#64)
    (table : HeightTable p (r 12) b hs m) (tableStack : Apart (r 2 - 4688#64, 4688) (r 12, 16))
    (heightsStack : Apart (r 2 - 4688#64, 4688) (b, 4 * hs.length))
    (same : hs.length = tx.body.inputs.val.length) (chain : BranchAt p (e :: rest) m)
    (tip : r 13 = e.1) (some : rest ≠ []) (low : ∀ h ∈ hs, h ≤ rest.length)
    (small : rest.length + 2 ^ 16 ≤ 2 ^ 31) :
    Leads p lib ⟨coreRV64SequenceLocksBase, r, m⟩
      (Returned ⟨coreRV64SequenceLocksBase, r, m⟩
        [(r 2 - 4688#64, 4688), (b, 4 * hs.length)] fun q _ =>
        q 10 = if sequenceLocks enforce tx.body hs rest.length rest.headers then 1#64
          else 0#64) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .sequenceLocks
  have live := (chain.2).live host some
  have still : Frozen p m m := .refl
  have chain' := fun _ : Unit => chain
  rv_run code'
  refine call (cell := cell) host code index moves inverses link stack object flags
    ?_ tableStack heightsStack same (chain' ()) still some low small ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact table.keep (r := (r 2 - 4688#64, 4688)) (by region) tableStack heightsStack
  · region
  · constructor <;> rv_fact
  all_goals rv_fact
  decide

end BtcLean.Impl.ISA.RV64.Chain
