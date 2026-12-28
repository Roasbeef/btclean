import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptHeader
import BtcLean.Impl.ISA.RV64.Chain.HeaderChoice

/-!
  # The machine code of btcd follows the best valid header chain

  This is the claim about maybeAcceptBlockHeader for a caller with the usual
  flags. The state in memory before and behind the function has the same form. So
  the claim holds for any number of headers one after another.

  Checked claims:
  * `HeaderChoice.congr`: the choice only depends on known blocks.
  * `leads_headerChoice`: if the header chain in memory is a valid one with the
    most work, then this is still true when the function returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u : Nat → Word}
  {m : Memory} {i v w₁ w₂ : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop} {skip : Bool} {cost n : Nat} {status status' : Hash256 → Word}
  {pending pending' : Hash256 → Prop}

/-- The choice only depends on known blocks. -/
theorem HeaderChoice.congr (h : HeaderChoice P T status pending H)
    (same : ∀ K, T K ≠ [] → status' K = status K) (fewer : ∀ K, pending' K → pending K) :
    HeaderChoice P T status' pending' H :=
  { h with light := fun K some wait => (same K some).symm ▸ h.light K some (fewer K wait) }

private theorem two_flags (x : Word) (none : x &&& 3#64 = 0#64) :
    x &&& 1#64 = 0#64 ∧ x &&& 2#64 = 0#64 := by
  bv_decide

/-- The header chain in memory is a valid one with the most work, and the
function keeps it so. -/
theorem leads_headerChoice (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G m)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks)
      (G.deep + 808 + 248) cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (given : HeaderGiven G V P S (u 10) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 11) h) (store : HeadersAt G V P S m i v s T H)
    (choice : HeaderChoice P T (statusOf S s.node) s.waits H)
    (word : readLE m (u 10 + 240#64) 8 = w₁) (word' : readLE m (u 10 + 248#64) 8 = w₂)
    (positive : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (flags : u 12 &&& 3#64 = 0#64) (flag' : u 13 &&& 0xff#64 = flagWord skip)
    (few : ∀ K, (T K).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 84 * G.fee + 1264 + (V.total s.count + V.total s.dirty.card) + 16 * (n + 1009) ≤
      cost)
    (same : T h.hash ≠ [] → T h.hash = h :: T h.prevBlockHash) :
    Leads G.p G.lib ⟨btcdRV64AcceptHeaderBase, u, m⟩
      (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩
        (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost fun q heap =>
          ∃ N s' T' H', HeadersAt G V P (S.keep heap N) heap i v s' T' H' ∧
            HeaderChoice P T' (statusOf (S.keep heap N) s'.node) s'.waits H' ∧
            (∃ status' pending', NodeOutcome G P m false true skip times good last T
              (statusOf S s.node) s.waits H h q heap T' status' pending' H') ∧
            (∀ K, (T' K).length ≤ n + 1) ∧ s'.count ≤ s.count + 1 ∧
            (∀ r ∈ N, Fresh G m heap [] r) ∧
            ∀ r ∈ s'.ranges, Fresh G m heap s.ranges r ∧ Able G (S.keep heap N) r) := by
  have zero : u 12 &&& 1#64 = flagWord false ∧ (u 12 &&& 2#64 == 0#64) = true := by
    have both := two_flags _ flags
    exact ⟨both.1, by rw [both.2]; rfl⟩
  refine (leads_acceptHeader rt big math sort hashes blocks copy lib code ready able spill given
    head store word word' positive bounds (fun _ => rfl) zero.1 flag' few small cheap).mono
    fun t back => { back with out := ?_ }
  obtain ⟨N, s', T', status', pending', H', result, after, state, wait, count, news, ranges⟩ :=
    back.out
  rw [zero.2] at result
  have choice' := result.choice choice store.heads bounds.2.2.1 same
  refine ⟨N, s', T', H', after, choice'.congr state wait, ⟨_, _, result⟩, ?_, count, news, ranges⟩
  cases result with
  | refused | known | storedBest | storedSide => exact fun K => (few K).trans n.le_succ
  | best | side | failed => exact grown_length few

end BtcLean.Impl.ISA.RV64.Chain
