import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptChecks
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptHash
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptNode
import BtcLean.Impl.ISA.RV64.Chain.HeaderPass
import BtcLean.Impl.ISA.RV64.Chain.HeaderRefusal

/-!
  # The first part of maybeAcceptBlockHeader in btcd on RV64

  This part only reads the maps of the block index and the view of the header
  chain. So both are inputs here.

  Checked claims:
  * `leads_acceptFirst`: the function refuses the header, or it returns true for
    a block on the header chain, or it goes on with a header that has passed all
    checks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u : Nat → Word} {m : Memory}
  {i v p p' c t o g w₁ w₂ at_ at' : Word} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {n cost e e' : Nat} {H : Hash256} {h : BlockHeader}
  {out : (Nat → Word) → Memory → Prop} {fast skip : Bool} {P : HeaderChainParams}
  {times : Nat → Prop} {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}
  {more more' : Word → Memory → Prop} {s : State}

/-- The results of the first part. It refuses the header, or the block is on the
header chain that ends with the block `H`. -/
def FirstResult (G : Program) (m : Memory) (refusal : Nat → Prop) (T : Hash256 → List BlockHeader)
    (status : Hash256 → Word) (H : Hash256) (h : BlockHeader) (q : Nat → Word) (heap : Memory) :
    Prop :=
  (∃ c, refusal c ∧ Refused G m (some c) q heap) ∨
    T h.hash ≠ [] ∧ status h.hash &&& 12#64 = 0#64 ∧ T h.hash <:+ T H ∧ NodePassed q

/-- The next stretch of the first part. -/
private theorem next_phase
    (path : Leads G.p G.lib s (AcceptPhase G S u m i v p cost e out at_ more))
    (next : ∀ a q heap, AcceptState G S u m i v p a cost e q heap → more a heap →
      Frozen G.p s.mem heap →
      Leads G.p G.lib ⟨at_, q, heap⟩ (AcceptPhase G S u m i v p' cost e' out at' more')) :
    Leads G.p G.lib s (AcceptPhase G S u m i v p' cost e' out at' more') := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨back | ⟨at_, a, st, more⟩, frozen⟩ := both
  · exact .done (.inl back)
  · obtain ⟨_, q, heap⟩ := t
    subst at_
    exact next a q heap st more frozen

/-- The first part of maybeAcceptBlockHeader. -/
theorem leads_acceptFirst (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (work : Linked G.p BtcdWorkRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m) (context : Linked G.p BtcdContextRV64.image m)
    (points : Linked G.p BtcdCheckpointRV64.image m) (time : Linked G.p BtcdTimeRV64.image m)
    (accept : Linked G.p BtcdAcceptRV64.image m) (indexes : Linked G.p BtcdIndexRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (logger : Logger G S 0xa77560#64 t o g)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 808 + 248) cost)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (places : HeaderSite G S (u 10) i v) (index : IndexAt G V S i f n) (atTree : TreeAt G S f T)
    (tree : HeaderTree P T) (view : ViewAt G S v (f (hashKey H)) (T H))
    (free : readLE m (i + 40#64) 4 = 0#64) (free' : readLE m v 4 = 0#64)
    (head : HeaderAt G S (u 11) h) (net : NetworkAt G S (u 10) P.pow)
    (versions : VersionsAt S (readLE S.start (u 10 + 48#64) 8) P.version)
    (clock : ClockAt G S (u 10) c times) (checks : Checkpoints G S (u 10) w₁ w₂ good last)
    (word : readLE m (u 10 + 240#64) 8 = w₁) (word' : readLE m (u 10 + 248#64) 8 = w₂)
    (positive : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (flags : u 12 &&& 1#64 = flagWord fast) (flag' : u 13 &&& 0xff#64 = flagWord skip)
    (cheap : 63 * G.fee + 1264 ≤ cost) :
    Leads G.p G.lib ⟨btcdRV64AcceptHeaderBase, u, m⟩
      (AcceptPhase G S u m i v (f (hashKey h.prevBlockHash)) cost
        (cost - G.fee - 12 * G.fee - (50 * G.fee + 1264))
        (FirstResult G m (HeaderRefusal P fast (u 12 &&& 2#64 == 0#64) skip times good last T
          (statusOf S f) h) T (statusOf S f) H h) 0x2da014#64 fun a _ =>
          AcceptFrame G u i v ∧ a = f (hashKey h.hash) ∧ (T h.hash ≠ [] → ¬T h.hash <:+ T H) ∧
            HeaderPass P fast (u 12 &&& 2#64 == 0#64) skip times good last T (statusOf S f) h) := by
  have parts := accept_parts accept
  refine next_phase (leads_askParent rt lib types jumps parts indexes places index atTree head ready
    spill (by omega) free free' word word' (fun _ _ none back => .inl ⟨_, .orphan none, back⟩)
    fun _ _ some bad back => .inl ⟨_, .parent some bad, back⟩)
    fun a q heap st ⟨site, known, clean, word, word'⟩ frozen => ?_
  dsimp only at frozen
  rv_transport frozen
  refine next_phase (leads_acceptHash hashes parts site head st word word' (by omega))
    fun a q heap st ⟨hash, word, word'⟩ frozen => ?_
  dsimp only at frozen
  rv_transport frozen
  refine next_phase (leads_acceptNode rt lib types jumps parts indexes views site places index
    atTree tree view st hash word word' (by omega)
    (fun _ _ some bad back => .inl ⟨_, .broken some bad, back⟩)
    (fun _ _ some bad back => .inl ⟨_, .descends some bad, back⟩)
    fun _ _ some clean on back => .inr ⟨some, clean, on, back⟩)
    fun a q heap st ⟨own, other, word, word'⟩ frozen => ?_
  dsimp only at frozen
  rv_transport frozen
  refine (leads_acceptChecks rt big math sort hashes jumps work code context points time parts types
    logs tables globals logger site head net versions clock checks atTree tree positive bounds flags
    flag' st known word word' (by omega) (fun _ _ c bad back => .inl ⟨c, .sanity c bad, back⟩)
    fun _ _ c bad back => .inl ⟨c, .context c bad, back⟩).mono
    fun t phase => phase.imp_right fun ⟨at_, a', st, same, one, two⟩ => ⟨at_, a', st, site,
      same.trans own, fun some => (other some).2, known, clean, fun some => (other some).1, one,
      two⟩

end BtcLean.Impl.ISA.RV64.Chain
