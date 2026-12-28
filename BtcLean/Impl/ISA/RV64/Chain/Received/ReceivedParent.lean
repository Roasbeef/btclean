import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The parent of the new block in `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedParent`: if the parent has no transaction count, the function records the
    block behind the parent and returns. Otherwise it continues with the queue.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell chainman e prev txs st : Word}
  {u : Nat → Word} {m : Memory} {t : Shape} {key val : Word → Word} {K : ChainPlace} {c : Nat}
  {post : State → Prop}

/-- A sign extension does not change the flags that the test reads. -/
private theorem flags_signed (w : BitVec 32) :
    w.signExtend 64 &&& 96#64 = w.setWidth 64 &&& 96#64 ∧
      w.signExtend 64 &&& 6#64 = w.setWidth 64 &&& 6#64 := by
  constructor <;> bv_decide

set_option maxRecDepth 65536 in
/-- `ReceivedBlockTransactions` adds the pair of the parent and the block in S1 to the map of
blocks that wait for their parent, if the parent has no transaction count and its header is
valid. -/
theorem leads_receivedParent (calls : ReceivedCalls p lib H K c) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560)
    (map : PairsAt p H (chainman + 2600#64) t key val m)
    (gap : ∀ q ∈ pairParts (chainman + 2600#64) t.list, Apart (u 2 - 4160#64, 4560) q)
    (room : ∃ k, H.room m (k + c))
    (u9 : u 9 = e) (u21 : u 21 = chainman) (u25 : u 25 = cell)
    (link : Shown p.readable 8 (e + 8#64, 8)) (up : readLE m (e + 8#64) 8 = prev)
    (above : prev ≠ 0#64 → Shown p.readable 8 (prev + 80#64, 8) ∧
      Shown p.readable 4 (prev + 88#64, 4) ∧ readLE m (prev + 80#64) 8 = txs ∧
      readLE m (prev + 88#64) 4 = st)
    (queue : prev = 0#64 ∨ txs ≠ 0#64 → ∀ v : Nat → Word, v 2 = u 2 → v 9 = e →
      v 21 = chainman → v 25 = cell → Keeps [2, 3, 4, 9, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 350#64, v, m⟩ post)
    (exit : prev ≠ 0#64 → txs = 0#64 → ∀ (v : Nat → Word) (fin : Memory),
      (st &&& 96#64 = 0#64 ∧ st &&& 6#64 ≠ 0#64 ∧
          (∃ (t' : Shape) (n : Word) (xs zs : List Word), t.list = xs ++ zs ∧
            t'.list = xs ++ n :: zs ∧ (∀ x ∈ xs, (key x).toNat ≤ prev.toNat) ∧
            (∀ x ∈ zs, prev.toNat < (key x).toNat) ∧ Unused H m (n, 48) ∧
            PairsAt p H (chainman + 2600#64) t' (Function.update key n prev)
              (Function.update val n e) fin ∧
            Since H [] ((u 2 - 4160#64, 4360) :: pairParts (chainman + 2600#64) t.list) c m fin)) ∨
        ¬(st &&& 96#64 = 0#64 ∧ st &&& 6#64 ≠ 0#64) ∧ fin = m →
      Frozen p m fin → Copy m fin (u 2 + 200#64) (u 2 + 200#64) 200 → v 2 = u 2 →
      v 25 = cell → Keeps [2, 3, 4, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 838#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 340#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · exact queue (.inl none) _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  obtain ⟨count, validity, txs', status⟩ := above some
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_branch (fun zero => ?_) fun nonzero => ?_
  swap
  · exact queue (.inr nonzero) _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  have small : (st.setWidth 32).setWidth 64 = st := by rw [← status, clip_four]
  have ⟨low96, low6⟩ := flags_signed (st.setWidth 32)
  rw [small] at low96 low6
  have code' := code.chain .receivedBlock
  rv_run code' 832
  rw [low96]
  rv_run code'
  refine leads_branch (fun clean => ?_) fun failed => ?_
  swap
  · refine exit some zero _ m (.inr ⟨fun both => failed both.1, rfl⟩) .refl (fun _ _ => rfl)
      ?_ ?_ ?_
    · rv_fact
    · rv_fact
    · rv_keeps
  rv_run code'
  rw [low6]
  refine leads_branch (fun level => ?_) fun valid => ?_
  · refine exit some zero _ m (.inr ⟨fun both => both.2 level, rfl⟩) .refl (fun _ _ => rfl)
      ?_ ?_ ?_
    · rv_fact
    · rv_fact
    · rv_keeps
  rv_run code'
  have pair : Part (u 2 + 184#64, 16) (u 2 - 4160#64, 4560) := by region
  have callee : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
  refine leads_pause (known := fun m1 => Changes [(u 2 + 184#64, 16)] m m1 ∧
    readLE m1 (u 2 + 184#64) 8 = prev ∧ readLE m1 (u 2 + 184#64 + 8#64) 8 = e ∧
    Host p lib cell m1 ∧ ChainCode p m1) ⟨by region, by rv_fact, by rv_fact, by assumption,
      by assumption⟩ ?_
  intro m1 ⟨stores, first, second, host, code⟩
  have step : Since H [] [(u 2 + 184#64, 16)] 0 m m1 :=
    .changes stores (List.forall_mem_singleton.mpr (used_part taken pair))
  have map1 := map.since step (by simp)
    (List.forall_mem_singleton.mpr fun r mem => (gap r mem).mono pair)
  have taken1 := step.owned taken
  have stack1 : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
  have gap1 (r : Word × Nat) (mem : r ∈ pairParts (chainman + 2600#64) t.list) :
      Apart (u 2 - 4096#64, 4096) r := (gap r mem).mono callee
  have shown : Shown p.readable 8 (u 2 + 184#64, 16) := by region
  have off : Apart (u 2 - 4096#64, 4096) (u 2 + 184#64, 16) := by region
  have left : ∃ j, H.room m1 (j + c) := room.imp fun _ all => step.room _ all
  have stackTaken : H.Owned m1 (u 2 - 4096#64) 4096 := used_part taken1 callee
  have header : 2592#64 + chainman + 8#64 = chainman + 2600#64 := by
    rw [BitVec.add_comm 2592#64, BitVec.add_assoc]; rfl
  refine leads_handed (calls.emplaces (h := chainman + 2600#64) (t := t) (key := key)
    (val := val) (a := u 2 + 184#64) (k := prev) (v := e) ⟨?_, ?_, ?_⟩ map1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    host.keep fun q heap q2 saves keeps out same => ?_
  · exact (by decide : (2938590#64 : Word).toNat % 2 = 0)
  · exact stack1
  · exact stackTaken
  · exact gap1
  · change 2592#64 + chainman + 8#64 = chainman + 2600#64
    exact header
  · rv_fact
  · exact shown
  · exact off
  · rv_fact
  · rv_fact
  · exact left
  obtain ⟨t', n, xs, zs, split, order, low, high, fresh, map', total⟩ := out
  replace code := code.frozen same
  have code' := code.chain .receivedBlock
  change Leads p lib ⟨2938590#64, q, heap⟩ post
  rv_run code' 838
  have own : Changes [(u 2 - 4160#64, 4560)] m m1 := changes_parts stores
    (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, pair⟩)
  have inner : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4360) := by region
  have outer : Part (u 2 + 184#64, 16) (u 2 - 4160#64, 4360) := by region
  have whole : Since H [] ((u 2 - 4160#64, 4360) :: pairParts (chainman + 2600#64) t.list)
      c m heap := Nat.zero_add c ▸
    (step.parts (T := (u 2 - 4160#64, 4360) :: pairParts (chainman + 2600#64) t.list)
      (List.forall_mem_singleton.mpr ⟨_, .head _, outer⟩)).trans total (by simp)
      (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, inner⟩,
        fun r mem => .inl ⟨r, .tail _ mem, .refl⟩⟩)
  have back : Part (u 2 + 200#64, 200) (u 2 - 4160#64, 4560) := by region
  have far : Apart (u 2 - 4096#64, 4096) (u 2 + 200#64, 200) := by region
  have near : Apart (u 2 + 184#64, 16) (u 2 + 200#64, 200) := by region
  have copy : Copy m heap (u 2 + 200#64) (u 2 + 200#64) 200 :=
    copy_trans (total.copy (used_part taken1 back) (List.forall_mem_cons.mpr
      ⟨far, fun r mem => ((gap r mem).mono back).symm⟩))
      (changes_copy stores (List.forall_mem_singleton.mpr near))
  have cell' : q 25 = cell := (saves 25 (by decide)).trans (by rv_fact)
  refine exit some zero q heap (.inl ⟨clean, valid, t', n, xs, zs, split, order, low, high,
    fresh.since step, map', whole⟩)
    ((changes_frozen own (List.forall_mem_singleton.mpr stack.write)).trans same) copy
      (q2.trans (by rv_fact)) cell' ?_
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact q2.trans rfl
  · exact (saves 3 (by decide)).trans rfl
  · exact (saves 4 (by decide)).trans rfl
  · exact (saves 27 (by decide)).trans rfl

end BtcLean.Impl.ISA.RV64.Chain
