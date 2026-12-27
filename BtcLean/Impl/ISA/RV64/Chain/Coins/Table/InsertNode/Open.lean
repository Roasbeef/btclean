import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FrameHeld
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Site

/-!
# The start of the function that adds an entry to a coin cache on RV64

Checked claims:

* `insertOpen`: the function has the answer of the growth policy.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {e : Entry} {r : Nat → Word} {m : Memory}

/-- The answer of the growth policy. -/
def GrowthAnswer (s : CacheShape) (u : Nat → Word) : Prop :=
  u 10 = 0#64 ∨ u 10 ≠ 0#64 ∧ ∃ n, 2 ≤ n ∧ n ≤ 4 * s.entries.length + 32 ∧
    u 11 = BitVec.ofNat 64 n ∧ 2 * s.count ≤ n

set_option maxRecDepth 65536 in
/-- The function has saved its registers and asked the growth policy. -/
theorem insertOpen (site : InsertNodeSite p lib H v s e cell r m) :
    Leads p lib ⟨coreRV64InsertNodeBase, r, m⟩
      (Reached (coreRV64InsertNodeBase + 70#64) fun u heap =>
        Framed p lib H cell 96 4352 72 insertSaves insertSame [(v + 432#64, 8)] 0 r u m heap ∧
          GrowthAnswer s u ∧ u 8 = v + 368#64 ∧ u 9 = BitVec.ofNat 64 (s.bucketOf e.key) ∧
          u 18 = e.node ∧ u 19 = outPointHash s.k0 s.k1 e.key ∧ u 20 = cell) := by
  obtain ⟨setting, link, stack, taken, cache, off, -, -, -, -, -, table, bucket, code, node, one,
    less, -⟩ := site
  have object := cache.object
  have objectOff := off _ (.head _)
  have count := cache.count
  have size := cache.size
  have factor := cache.factor
  have few := cache.few
  have growth := setting.growth
  have small : s.entries.length < 8388600 := less
  have start := fun _ : Unit => setting
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have code' := setting.code .insertNode
  rv_run code'
  rv_call (leads_growthDouble (n := s.count) (k := s.entries.length) growth
    (factor := Eq.trans (b := readLE m (v + 424#64) 4) (by rv_fact) factor) (small := by omega))
    with q out changes answer
  rv_run code' 70
  refine leads_pause (known := fun out => Changes [(r 2 - 4352#64, 4352), (v + 432#64, 8)] m out ∧
    SavedAt r out insertSaves ∧ readLE out (r 2 - 72#64) 8 = readLE out cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro heap ⟨all, saved, sg⟩
  have writes : ∀ q ∈ [(r 2 - 4352#64, 4352), (v + 432#64, 8)], Span p.writable q.1 q.2 := by
    simpa using ⟨stack.write, by region⟩
  have owned : ∀ q ∈ [(r 2 - 4352#64, 4352), (v + 432#64, 8)], H.Owned m q.1 q.2 := by
    simpa using ⟨taken, taken_part cache.taken (by region)⟩
  have same : Frozen p m heap := changes_frozen all writes
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, saved, sg, .changes all owned⟩, answer, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
