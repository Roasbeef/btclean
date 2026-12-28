import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessAccept
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessOrphan
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessParent
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessSanity

/-!
  # btcd's ProcessBlock behind the hash of the block

  Checked claims:
  * `leads_processBody`: the function has the lock and the hash. It reaches one of its returns, if
    no orphan waits for the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k N cost j : Nat} {back x fl fl₀ p p₀ d g w : Word} {B : BtcLean.Block}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop}
  {behind : List BtcLean.Block → Prop}

/-- A header without an error has a valid proof of work. -/
private theorem work_of_verdict {limit : Int} {h : BlockHeader} {check : Bool}
    (verdict : SanityVerdict limit h check times none) : powVerdict limit h check = none := by
  have any : ∀ error, SanityVerdict limit h check times error → error = .none →
      powVerdict limit h check = .none := fun error verdict eq => by
    cases verdict with
    | pow code bad => cases eq
    | time now good shown => exact good
  exact any _ verdict rfl

set_option maxRecDepth 65536 in
/-- The function refuses the block, adds it to the orphan pool or gives it to the database. -/
theorem leads_processBody
    (h : ProcessState G V C O S H s t W c depth e back x fl₀ p₀ B j bxs hs ms os f T k P q m)
    (flags : readLE m (H.sp + 240#64) 4 = fl) (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (math : BigArithmetic G)
    (deep : G.deep + 1600 ≤ depth) (deep' : C.deep + 1088 ≤ depth) (deepO : O.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 224#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (box : BlockBoxAt G S x B)
    (boxes : ∀ i < B.txs.val.length,
      bxs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : B.size < 2 ^ 31) (lends : Lends G C S H.b x B)
    (shown : Shown G.p.readable 1 (S.data x, 1)) (arg : q 10 = p)
    (text : Text G S p B.header.hash.bytes)
    (first : ∀ h l, T B.header.hash = h :: l → h = B.header)
    (context : ∀ bs, KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs →
      ContextGiven G C S H.b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers 0#64 0#64
        (fun _ _ => true) (· = .none) ∧ bs.length + 1 < 2 ^ 27)
    (chain : ∀ bs, KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs → behind bs)
    (few : c.chain.length < 2 ^ 27) (slow : fl &&& 1#64 = 0#64) (check : fl &&& 2#64 = 0#64)
    (none : ∀ K' y B', P K' = some (y, B') → B'.header.prevBlockHash ≠ B.header.hash)
    (fits : c.count ≤ N)
    (connects : ∀ bs, KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs →
      chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
        Accepted C (B :: bs))
    (cost_le : ∀ i ≤ c.count, ∀ j ≤ c.count + 2 * B.size, ∀ bs : List BtcLean.Block,
      KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs →
      joinCost G V C B i k s.dirty.card bs c.chain j ≤ cost)
    (cheap : 14 * G.fee + 2 * C.cost N + sanityCost G Z B.txs.val + cost + O.cost ≤ e) :
    Leads G.p G.lib ⟨0x2edb2a#64, q, m⟩
      (ProcessEnds G V C O S H times c depth back x fl T P B behind) := by
  have lib := libs.best.index
  have coins := libs.best.coins
  refine (leads_processFirst h flags slow libs given (by omega) (by omega) frame spill arg text fits
    (by omega)).bind fun o result => ?_
  rcases result with ⟨at_, new, unknown, later⟩ |
    ⟨old, a, ks, cs, i, at_, le, refused, stop⟩
  swap
  · refine .done (ProcessStop.ends a at_ stop ?_)
    rw [refused.2.1, refused.2.2]
    exact .known le old
  obtain ⟨_, q₁, m₁⟩ := o
  subst at_
  obtain ⟨ks, cs, i, hs', le, state⟩ := later
  refine (leads_processSanity state libs given (by omega) frame spill box boxes shown
    (by omega) check (by omega)).bind fun o result => ?_
  rcases result with ⟨at_, verdict, body, slot, later⟩ |
    ⟨⟨error, verdict, bad⟩, a, ks', cs', i', at_, le', refused, stop⟩
  swap
  · refine .done (ProcessStop.ends a at_ stop ?_)
    rw [refused.2.1, refused.2.2]
    exact .invalid (le'.trans le) verdict bad
  obtain ⟨_, q₂, m₂⟩ := o
  subst at_
  obtain ⟨ks', cs', i', hs'', le', state⟩ := later
  have block : NewBlock G C S c.stored x bxs B :=
    ⟨box, boxes, small, work_of_verdict verdict, body, new⟩
  refine (leads_processParent state libs given (by omega) (by omega) frame spill slot
    box.msg.header.previous (N := N) (le'.trans (le.trans fits)) (by omega)).bind fun o result => ?_
  obtain ⟨later, at_⟩ := result
  obtain ⟨ks'', cs'', i'', hs₃, le'', state⟩ := later
  have count : i'' ≤ c.count := le''.trans (le'.trans le)
  obtain ⟨_, q₃, m₃⟩ := o
  rcases at_ with ⟨at_, stored⟩ | ⟨at_, stored, slot'⟩
  · subst at_
    obtain ⟨bs, parent, -⟩ := state.blocks.tree.known _ stored
    obtain ⟨context, short⟩ := context bs parent
    refine (leads_processAccept state libs given math (by omega) (by omega) frame spill lock parent
      (chain bs parent) context block verdict lends shown text first short few slow none
      (connects bs parent) (cost := cost) (fun j le₃ => cost_le i'' count j
        (le₃.trans (Nat.add_le_add_right count _)) bs parent) (by omega)).mono fun o ends => ?_
    exact ProcessEnds.trans (c := c) (i := i'') ends .refl .nil ⟨rfl, rfl, rfl, rfl⟩
      (fun _ => id) count
  · subst at_
    refine (leads_processOrphan (behind := behind) state libs given (by omega) deepO frame spill box
      boxes verdict body text slot' box.msg.header.previous stored unknown (by omega)).mono
      fun o ends => ?_
    exact ProcessEnds.trans (c := c) (i := i'') ends .refl .nil ⟨rfl, rfl, rfl, rfl⟩
      (fun _ => id) count

end BtcLean.Impl.ISA.RV64.Chain
