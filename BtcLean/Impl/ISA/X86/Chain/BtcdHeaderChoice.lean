import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptHeader

/-!
  # The machine code of btcd on x86-64 follows the best valid header chain

  This is the claim about maybeAcceptBlockHeader for a caller with the usual
  flags. The state in memory before and behind the function has the same form. So
  the claim holds for any number of headers one after another.

  Checked claims:
  * `leads_headerChoice`: if the header chain in memory is a valid one with the
    most work, then this is still true when the function returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (HeaderChoice HeaderStore HeadersAt grown_length)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView flagWord statusOf)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {P : HeaderChainParams} {u : Nat → Word}
  {m : Memory} {i v w₁ w₂ fs : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader}
  {H : Hash256} {h : BlockHeader} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop} {skip : Bool} {cost n : Nat} {status status' : Hash256 → Word}
  {pending pending' : Hash256 → Prop} {f : Flags}

/-- The choice only depends on known blocks. -/
private theorem choice_congr (h : HeaderChoice P T status pending H)
    (same : ∀ K, T K ≠ [] → status' K = status K) (fewer : ∀ K, pending' K → pending K) :
    HeaderChoice P T status' pending' H :=
  { h with light := fun K some wait => (same K some).symm ▸ h.light K some (fewer K wait) }

private theorem two_flags (x : Word) (none : x &&& 3#64 = 0#64) :
    x &&& 1#64 = 0#64 ∧ x &&& 2#64 = 0#64 := by
  have part (k : Word) (sub : 3#64 &&& k = k) : x &&& k = 0#64 := by
    rw [← sub, ← BitVec.and_assoc, none, BitVec.zero_and]
  exact ⟨part 1#64 rfl, part 2#64 rfl⟩

/-- The header chain in memory is a valid one with the most work, and the
function keeps it so. -/
theorem leads_headerChoice (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G) (blocks : BlockLibrary G) (copy : SliceCopy G)
    (lib : IndexLibrary G V) (code : AcceptCode G m)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks)
      (G.deep + 816 + 256) cost)
    (able : ∀ r ∈ s.map ++ s.marks, Able G.base S r)
    (away : ∀ r ∈ s.map ++ s.marks, Away r [(u 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (given : HeaderGiven G V P S (u 0) i v w₁ w₂ times good last)
    (head : HeaderAt G S (u 3) h) (store : HeadersAt G.base V P S m i v s T H)
    (choice : HeaderChoice P T (statusOf S s.node) s.waits H)
    (word : readLE m (u 0 + 240#64) 8 = w₁) (word' : readLE m (u 0 + 248#64) 8 = w₂)
    (positive : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (flags : u 1 &&& 3#64 = 0#64) (flag' : BitVec.setWidth 8 (u 7) = if skip then 1#8 else 0#8)
    (few : ∀ K, (T K).length ≤ n) (small : n + 1009 < 2 ^ 29)
    (cheap : 84 * G.fee + 1264 + (V.total s.count + V.total s.dirty.card) + 16 * (n + 1009) ≤
      cost)
    (same : T h.hash ≠ [] → T h.hash = h :: T h.prevBlockHash) :
    Leads G.p G.lib ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩
      (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩
        (acceptRanges u i v s.array s.room ++ (s.map ++ s.marks)) cost fun q heap =>
          ∃ N s' T' H', HeadersAt G.base V P (S.keep heap N) heap i v s' T' H' ∧
            HeaderChoice P T' (statusOf (S.keep heap N) s'.node) s'.waits H' ∧
            (∃ status' pending', NodeOutcome G P m false true skip times good last T
              (statusOf S s.node) s.waits H h q heap T' status' pending' H') ∧
            (∀ K, (T' K).length ≤ n + 1) ∧ s'.count ≤ s.count + 1 ∧
            (∀ r ∈ N, Fresh G.base m heap [] r) ∧
            ∀ r ∈ s'.ranges, Fresh G.base m heap s.ranges r ∧
              Able G.base (S.keep heap N) r) := by
  have zero : u 1 &&& 1#64 = flagWord false ∧ (u 1 &&& 2#64 == 0#64) = true := by
    have both := two_flags _ flags
    exact ⟨both.1, by rw [both.2]; rfl⟩
  refine (leads_acceptHeader rt big math sort hashes blocks copy lib code ready able away spill
    given head store word word' positive bounds (fun _ => rfl) zero.1 flag' few small cheap).mono
    fun t back => { back with out := ?_ }
  obtain ⟨N, s', T', status', pending', H', result, after, state, wait, count, news, ranges⟩ :=
    back.out
  rw [zero.2] at result
  have choice' := result.choice choice store.heads bounds.2.2.1 same
  refine ⟨N, s', T', H', after, choice_congr choice' state wait, ⟨_, _, result⟩, ?_, count, news,
    ranges⟩
  cases result with
  | refused | known => exact fun K => (few K).trans n.le_succ
  | best | side | failed => exact grown_length few

end BtcLean.Impl.ISA.X86.Chain
