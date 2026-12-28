import BtcLean.Impl.ISA.RV64.Chain.HeaderPass
import BtcLean.Impl.ISA.RV64.Chain.HeaderRefusal
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptChecks
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptHash
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptNode

/-!
  # The first part of maybeAcceptBlockHeader in btcd on x86-64

  This part only reads the maps of the block index and the view of the header
  chain. So both are inputs here.

  Checked claims:
  * `leads_acceptFirst`: the function refuses the header, or it returns true for
    a block on the header chain, or it goes on with a header that has passed all
    checks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (HeaderPass HeaderRefusal HeaderTree)
open BtcLean.Impl.ISA.RV64.Go (Given HeaderSite IndexAt IndexView NetworkAt TreeAt VersionsAt ViewAt
  flagWord hashKey statusOf)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u : Nat → Word} {m : Memory} {g₀ : Flags}
  {i v p p' c t o j fs w₁ w₂ at_ at' : Word} {f : List (BitVec 8) → Word}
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
    (path : Leads G.p G.lib s (AcceptPhase G S u g₀ m fs i v p cost e out at_ more))
    (next : ∀ a q g heap, AcceptState G S u m i v p a cost e q heap → more a heap →
      Frozen (user G.p) s.mem heap →
      Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
        (AcceptPhase G S u g₀ m fs i v p' cost e' out at' more')) :
    Leads G.p G.lib s (AcceptPhase G S u g₀ m fs i v p' cost e' out at' more') := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨back | ⟨at_, base, a, st, more⟩, frozen⟩ := both
  · exact .done (.inl back)
  · obtain ⟨_, q, g, heap, _⟩ := t
    dsimp only at at_ base
    subst at_ base
    exact next a q g heap st more frozen

/-- The first part of maybeAcceptBlockHeader. -/
theorem leads_acceptFirst (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G) (lib : IndexLibrary G V)
    (work : Linked G.p BtcdWorkAMD64.image m)
    (code : Linked G.p BtcdHeaderAMD64.image m) (context : Linked G.p BtcdContextAMD64.image m)
    (points : Linked G.p BtcdCheckpointAMD64.image m) (time : Linked G.p BtcdTimeAMD64.image m)
    (parts : Linked G.p BtcdAcceptAMD64.image m) (indexes : Linked G.p BtcdIndexAMD64.image m)
    (views : Linked G.p BtcdViewAMD64.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (logger : Logger G S 0xfc67d0#64 t o j)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (places : HeaderSite G.base S (u 0) i v) (index : IndexAt G.base V S i f n)
    (atTree : TreeAt G.base S f T)
    (tree : HeaderTree P T) (view : ViewAt G.base S v (f (hashKey H)) (T H))
    (free : readLE m (i + 40#64) 4 = 0#64) (free' : readLE m v 4 = 0#64)
    (head : HeaderAt G S (u 3) h) (net : NetworkAt G.base S (u 0) P.pow)
    (versions : VersionsAt S (readLE S.start (u 0 + 48#64) 8) P.version)
    (clock : ClockAt G S (u 0) c times) (checks : Checkpoints G S (u 0) w₁ w₂ good last)
    (word : readLE m (u 0 + 240#64) 8 = w₁) (word' : readLE m (u 0 + 248#64) 8 = w₂)
    (positive : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (flags : u 1 &&& 1#64 = flagWord fast)
    (flag' : BitVec.setWidth 8 (u 7) = if skip then 1#8 else 0#8)
    (cheap : 63 * G.fee + 1264 ≤ cost) :
    Leads G.p G.lib ⟨btcdAMD64AcceptHeaderBase, u, g₀, m, fs⟩
      (AcceptPhase G S u g₀ m fs i v (f (hashKey h.prevBlockHash)) cost
        (cost - G.fee - 12 * G.fee - (50 * G.fee + 1264))
        (FirstResult G m (HeaderRefusal P fast (u 1 &&& 2#64 == 0#64) skip times good last T
          (statusOf S f) h) T (statusOf S f) H h) 0x7a4872#64 fun a _ =>
          a = f (hashKey h.hash) ∧ (T h.hash ≠ [] → ¬T h.hash <:+ T H) ∧
            HeaderPass P fast (u 1 &&& 2#64 == 0#64) skip times good last T (statusOf S f) h) := by
  refine next_phase (leads_askParent rt lib types parts indexes places index atTree head ready
    spill (by omega) free free' word word' (fun _ _ none back => .inl ⟨_, .orphan none, back⟩)
    fun _ _ some bad back => .inl ⟨_, .parent some bad, back⟩)
    fun a q g heap st ⟨known, clean, word, word'⟩ frozen => ?_
  dsimp only at frozen
  x_transport frozen
  refine next_phase (leads_acceptHash hashes parts ready spill head st word word' (by omega))
    fun a q g heap st ⟨hash, word, word'⟩ frozen => ?_
  dsimp only at frozen
  x_transport frozen
  refine next_phase (leads_acceptNode rt lib types parts indexes views ready spill places index
    atTree tree view st hash word word' (by omega)
    (fun _ _ some bad back => .inl ⟨_, .broken some bad, back⟩)
    (fun _ _ some bad back => .inl ⟨_, .descends some bad, back⟩)
    fun _ _ some clean on back => .inr ⟨some, clean, on, back⟩)
    fun a q g heap st ⟨own, other, word, word'⟩ frozen => ?_
  dsimp only at frozen
  x_transport frozen
  refine (leads_acceptChecks rt big math sort hashes work code context points time parts types
    logs tables globals logger ready spill head net versions clock checks atTree tree positive
    bounds flags flag' st known word word' (by omega)
    (fun _ _ c bad back => .inl ⟨c, .sanity c bad, back⟩)
    fun _ _ c bad back => .inl ⟨c, .context c bad, back⟩).mono
    fun t phase => phase.imp_right fun ⟨at_, base, a', st, same, one, two⟩ => ⟨at_, base, a', st,
      same.trans own, fun some => (other some).2, known, clean, fun some => (other some).1, one,
      two⟩

end BtcLean.Impl.ISA.X86.Chain
