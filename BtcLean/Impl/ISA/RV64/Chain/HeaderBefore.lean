import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.BeforeSite
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Probing
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Remainder
import BtcLean.Impl.ISA.RV64.Chain.MerkleScan

/-!
  # The search in a bucket of the header table in Core on RV64

  `_M_find_before_node` searches one bucket for a block hash. It returns the
  address of the word that leads to the node, or zero if there is no node with
  this hash.

  Checked claims:
  * `leads_headerBefore`: the result of the search.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h b cell : Word} {n : Nat}
  {ks xs ys before mine after : List Word} {name : Word → Hash256} {k : Hash256} {y : Word}
  {m heap : Memory} {r u : Nat → Word}

/-- The word that leads to the node with the block hash `k`. The result is zero if the
table has no such node. -/
def InFront (l : Word) (ks : List Word) (name : Word → Hash256) (k : Hash256) (a : Word) : Prop :=
  a = 0#64 ∧ k ∉ ks.map name ∨
    ∃ xs y ys, ks = xs ++ y :: ys ∧ name y = k ∧ a = xs.getLastD l

/-- The result of the call. -/
private abbrev Done (ks : List Word) (name : Word → Hash256) (k : Hash256) (h : Word)
    (r : Nat → Word) (m : Memory) : State → Prop :=
  Returned ⟨coreRV64HeaderBeforeBase, r, m⟩ [(r 2 - 4176#64, 4176)] fun q _ =>
    InFront (h + 16#64) ks name k (q 10)

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {l : Word} (site : BeforeSite p lib H h b n ks name k cell r m)
    (frame : ProbeFrame cell r u m heap) (u9 : u 9 = l) (same : Later p m heap)
    (result : InFront (h + 16#64) ks name k l) :
    Leads p lib ⟨coreRV64HeaderBeforeBase + 108#64, u, heap⟩ (Done ks name k h r m) := by
  obtain ⟨host, code, cover, link, stack, table, gap, key, shown, keyGap⟩ := site
  have host := host.frozen same
  have code := code.frozen same
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u2, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame
  have fixed := fixed_copy same guardFixed
  have code' := code .headerBefore
  rv_run code' 120
  rv_run code'
  rv_return
  exact result

/-- A node of the table that does not match does not have the hash. -/
private theorem absent (order : ks = xs ++ y :: after)
    (outside : ∀ x ∈ after, bucketOf n (name x) ≠ bucketOf n k)
    (none : ∀ x ∈ xs ++ [y], name x ≠ k) : k ∉ ks.map name := by
  intro mem
  obtain ⟨x, mem, same⟩ := List.mem_map.mp mem
  rw [order, ← List.singleton_append, ← List.append_assoc] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact none x mem same
  · exact outside x mem (by rw [same])

set_option maxRecDepth 65536 in
/-- Another node `z` follows the node `y`. -/
private theorem step {z : Word} {i : Nat} (site : BeforeSite p lib H h b n ks name k cell r m)
    (order : ks = xs ++ y :: z :: ys)
    (walk : Probing h (xs.getLastD (h + 16#64)) cell i k y r u m heap) (same : Later p m heap)
    (small : i < n) {post : State → Prop}
    (stop : bucketOf n (name z) ≠ i →
      ∀ v, Probing h y cell i k y r v m heap →
        Leads p lib ⟨coreRV64HeaderBeforeBase + 142#64, v, heap⟩ post)
    (go : bucketOf n (name z) = i → ∀ v, Probing h y cell i k z r v m heap →
      v 16 = hashCode (name z) → Leads p lib ⟨coreRV64HeaderBeforeBase + 88#64, v, heap⟩ post) :
    Leads p lib ⟨coreRV64HeaderBeforeBase + 64#64, u, heap⟩ post := by
  obtain ⟨host, code, cover, link, stack, table, gap, key, shown, keyGap⟩ := site
  have host := host.frozen same
  have code := code.frozen same
  have code' := code .headerBefore
  have here : y ∈ ks := by simp [order]
  have next := (table.nodes y here).next
  have away := gap (y, 200) (by simp [tableParts, here])
  have object := table.object
  have off := gap (h, 48) (by simp [tableParts])
  have count := table.count
  have link := (table.row.chain.next order).2
  rw [List.headD_cons] at link
  have mem : z ∈ ks := by simp [order]
  have node := table.nodes z mem
  have ⟨tail, tailFixed⟩ := node.tail
  have value := node.code
  have live := host.live (a := z) (by have := node.next.toShown; region)
  have few := table.few
  have lt : bucketOf n (name z) < n := Nat.mod_lt _ table.some
  obtain ⟨⟨u2, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg, changes⟩,
    u8, u9, u18, u19, u20, u21⟩ := walk
  rv_run code' 86 142
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  rv_run code' 86 142
  rw [bucket_word table.some few]
  refine leads_branch (fun same => ?_) fun other => ?_
  · rv_run code' 88
    refine go ((ofNat_same (by omega) (by omega)).mp same.symm) _ ?_ ?_
    · refine ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · rv_fact
  · refine stop (fun eq => other (by rw [eq])) _ ?_
    refine ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact

set_option maxRecDepth 65536 in
/-- The bucket has no node with the hash. -/
private theorem missing {l : Word} {i : Nat} (site : BeforeSite p lib H h b n ks name k cell r m)
    (walk : Probing h l cell i k y r u m heap) (same : Later p m heap)
    (none : k ∉ ks.map name) :
    Leads p lib ⟨coreRV64HeaderBeforeBase + 142#64, u, heap⟩ (Done ks name k h r m) := by
  have code' := (site.code.frozen same) .headerBefore
  obtain ⟨⟨u2, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg, changes⟩,
    u8, u9, u18, u19, u20, u21⟩ := walk
  rv_run code' 108
  refine finish site ?_ (by rv_fact) same (.inl ⟨rfl, none⟩)
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The hash code of the node `y` matches. The function compares the hashes. -/
private theorem compare {i : Nat} (site : BeforeSite p lib H h b n ks name k cell r m)
    (order : ks = xs ++ y :: ys)
    (walk : Probing h (xs.getLastD (h + 16#64)) cell i k y r u m heap) (same : Later p m heap)
    (go : name y ≠ k → ∀ v out, Probing h (xs.getLastD (h + 16#64)) cell i k y r v m out →
      Later p m out → Leads p lib ⟨coreRV64HeaderBeforeBase + 64#64, v, out⟩
        (Done ks name k h r m)) :
    Leads p lib ⟨coreRV64HeaderBeforeBase + 92#64, u, heap⟩ (Done ks name k h r m) := by
  have site' := site
  obtain ⟨host, code, cover, link, stack, table, gap, key, shown, keyGap⟩ := site'
  have host := host.frozen same
  have code := code.frozen same
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerBefore
  have here : y ∈ ks := by simp [order]
  have node := table.nodes y here
  have ⟨given, givenFixed⟩ := node.given
  have away := gap (y, 200) (by simp [tableParts, here])
  obtain ⟨⟨u2, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg, changes⟩,
    u8, u9, u18, u19, u20, u21⟩ := walk
  have node := node.frozen same
  have key : Spells (r 12) k.bytes heap := fun j lt =>
    (changes_copy changes (by simpa using keyGap) j (k.length_val ▸ lt)).trans (key j lt)
  have hashes := equal_hashes key node.name
  rv_run code'
  rv_call (leads_equalBytes (n := 32) (al := 1) (be := 1) cover) with q out changes1 answer
  rv_run code' 64 108
  refine leads_branch (fun eq => ?_) fun ne => ?_
  · have found : k = name y := hashes.mp (answer.1.mp eq)
    refine finish site ?_ (by rv_fact) same (.inr ⟨xs, y, ys, order, found.symm, rfl⟩)
    constructor <;> rv_fact
  · refine go (fun yes => ne (answer.1.mpr (hashes.mpr yes.symm))) _ _ ?_ same
    refine ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact

set_option maxRecDepth 65536 in
/-- The node `y` does not match. The walk goes on behind it. -/
private theorem onward (site : BeforeSite p lib H h b n ks name k cell r m)
    (order : ks = xs ++ y :: (mine ++ after))
    (inside : ∀ x ∈ mine, bucketOf n (name x) = bucketOf n k)
    (outside : ∀ x ∈ after, bucketOf n (name x) ≠ bucketOf n k)
    (none : ∀ x ∈ xs ++ [y], name x ≠ k)
    (walk : Probing h (xs.getLastD (h + 16#64)) cell (bucketOf n k) k y r u m heap)
    (same : Later p m heap) :
    Leads p lib ⟨coreRV64HeaderBeforeBase + 64#64, u, heap⟩ (Done ks name k h r m) := by
  have lt : bucketOf n k < n := Nat.mod_lt _ site.table.some
  induction mine generalizing xs y u heap with
  | nil =>
    rw [List.nil_append] at order
    have absent := absent order outside none
    cases after with
    | nil =>
      have site' := site
      obtain ⟨host, code, cover, link, stack, table, gap, key, shown, keyGap⟩ := site'
      have code' := (code.frozen same) .headerBefore
      have here : y ∈ ks := by simp [order]
      have next := (table.nodes y here).next
      have away := gap (y, 200) (by simp [tableParts, here])
      have link := (table.row.chain.next order).2
      rw [List.headD_nil] at link
      have walk' := walk
      obtain ⟨⟨u2, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg, changes⟩,
        u8, u9, u18, u19, u20, u21⟩ := walk'
      rv_run code' 142
      refine missing (y := y) (l := xs.getLastD (h + 16#64)) (i := bucketOf n k) site ?_ same absent
      refine ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    | cons z after =>
      exact step site order walk same lt (fun _ v walk => missing site walk same absent)
        fun eq => absurd eq (outside z (.head _))
  | cons z mine ih =>
    rw [List.cons_append] at order
    refine step site order walk same lt (fun other => absurd (inside z (.head _)) other)
      fun _ v walk v16 => ?_
    have order1 : ks = (xs ++ [y]) ++ z :: (mine ++ after) := by simp [order]
    have last : (xs ++ [y]).getLastD (h + 16#64) = y := by simp
    rw [← last] at walk
    have code' := (site.code.frozen same) .headerBefore
    have walk' := walk
    obtain ⟨⟨u2, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg, changes⟩,
      u8, u9, u18, u19, u20, u21⟩ := walk'
    have next (other : name z ≠ k) (v : Nat → Word) (out : Memory)
        (walk : Probing h ((xs ++ [y]).getLastD (h + 16#64)) cell (bucketOf n k) k z r v m out)
        (same : Later p m out) : Leads p lib ⟨coreRV64HeaderBeforeBase + 64#64, v, out⟩
          (Done ks name k h r m) := by
      refine ih order1 (fun x mem => inside x (.tail _ mem)) (fun x mem => ?_) walk same
      rcases List.mem_append.mp mem with mem | mem
      · exact none x mem
      · rwa [List.mem_singleton.mp mem]
    rv_run code' 64 92
    refine leads_branch (fun eq => ?_) fun ne => ?_
    · exact compare site order1 walk same next
    · exact next (fun same => ne (by rw [same])) v heap walk same

set_option maxRecDepth 65536 in
/-- `_M_find_before_node` returns the word that leads to the node with the block hash at A2
in the table A0. A1 is its bucket and A3 its hash code. -/
theorem leads_headerBefore (site : BeforeSite p lib H h b n ks name k cell r m) (r10 : r 10 = h)
    (r11 : r 11 = BitVec.ofNat 64 (bucketOf n k)) (r13 : r 13 = hashCode k) :
    Leads p lib ⟨coreRV64HeaderBeforeBase, r, m⟩
      (Returned ⟨coreRV64HeaderBeforeBase, r, m⟩ [(r 2 - 4176#64, 4176)] fun q _ =>
        InFront (h + 16#64) ks name k (q 10)) := by
  have site' := site
  obtain ⟨host, code, cover, link, stack, table, gap, key, shown, keyGap⟩ := site'
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have later : Later p m m := .refl
  have code' := code .headerBefore
  have object := table.object
  have start := table.start
  have some := table.some
  have few := table.few
  have lt : bucketOf n k < n := Nat.mod_lt _ some
  obtain ⟨before, mine, after, order, inside, outside, first⟩ := table.row.bucket lt
  have place := shown_word table.array.toShown lt
  have away : Apart (r 2 - 4176#64, 4176) (b + BitVec.ofNat 64 (8 * bucketOf n k), 8) :=
    (gap (b, 8 * n) (by simp [tableParts])).mono_right (part_slice (by omega))
  have off := gap (h, 48) (by simp [tableParts])
  have index := shift_three (bucketOf n k)
  rcases mine with _ | ⟨y, mine⟩
  · rw [ite_eq_left rfl] at first
    have none : k ∉ ks.map name := fun mem => by
      obtain ⟨x, mem, same⟩ := List.mem_map.mp mem
      rw [order, List.append_nil] at mem
      exact outside x (by simpa using mem) (congrArg _ same)
    rv_run code' 108
    refine finish site ?_ (by rv_fact) later (.inl ⟨rfl, none⟩)
    constructor <;> rv_fact
  · rw [ite_eq_right (List.cons_ne_nil _ _)] at first
    have order1 : ks = before ++ y :: (mine ++ after) := by simp [order]
    obtain ⟨front, q, mem, part⟩ := table.front order1
    have frontAway := (gap q mem).mono_right part
    have live := host.live (a := before.getLastD (h + 16#64)) (by have := front.toShown; region)
    have value := (table.row.chain.next order1).1
    have node := table.nodes y (by simp [order1])
    have ⟨tail, tailFixed⟩ := node.tail
    have hash := node.code
    rv_run code' 60
    refine leads_branch (fun zero => absurd zero live) fun _ => ?_
    have next (other : name y ≠ k) (v : Nat → Word) (out : Memory)
        (walk : Probing h (before.getLastD (h + 16#64)) cell (bucketOf n k) k y r v m out)
        (same : Later p m out) : Leads p lib ⟨coreRV64HeaderBeforeBase + 64#64, v, out⟩
          (Done ks name k h r m) := by
      refine onward site order1 (fun x mem => inside x (.tail _ mem))
        (fun x mem => outside x (List.mem_append_right _ mem)) (fun x mem => ?_) walk same
      rcases List.mem_append.mp mem with mem | mem
      · exact fun same => outside x (List.mem_append_left _ mem) (congrArg _ same)
      · rwa [List.mem_singleton.mp mem]
    rv_run code' 92 64
    refine leads_branch (fun eq => ?_) fun ne => ?_
    · refine compare site order1 ?_ later next
      refine ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · refine next (fun same => ne (by rw [same])) _ _ ?_ later
      refine ⟨by constructor <;> rv_fact, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
