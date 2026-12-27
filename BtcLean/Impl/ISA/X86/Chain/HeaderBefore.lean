import BtcLean.Impl.ISA.RV64.Chain.HeaderBefore
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.BeforeSite
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.HashPair
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.Probing

/-!
  # The search in a bucket of the header table in Core on x86-64

  `_M_find_before_node` searches one bucket for a block hash. It returns the
  address of the word that leads to the node, or zero if there is no node with
  this hash.

  Checked claims:
  * `leads_headerBefore`: the result of the search.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host BeforeSite Probing leads_headerBefore
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok} {h b fs : Word}
  {n : Nat} {ks xs ys mine after : List Word} {name : Word → Hash256} {k : Hash256} {y : Word}
  {m heap : Memory} {r u : Nat → Word} {f g : Flags}

/-- The result of the call. -/
private abbrev Done (ks : List Word) (name : Word → Hash256) (k : Hash256) (h : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) : State → Prop :=
  Returned saved ⟨coreAMD64HeaderBeforeBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
    InFront (h + 16#64) ks name k (q 0)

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

section
variable (site : BeforeSite p lib H h b n ks name k fs r m)
  (code : Linked p CoreIndexAMD64.image heap) (changes : Changes [(r 4 - 24#64, 24)] m heap)
  (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)

include site code changes sg

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {l : Word} (u4 : u 4 = r 4 - 24#64) (u8 : u 8 = l)
    (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r) (result : InFront (h + 16#64) ks name k l) :
    Leads p lib ⟨coreAMD64HeaderBeforeBase + 145#64, u, g, heap, fs⟩
      (Done ks name k h r f m fs) := by
  obtain ⟨host, _, link, df, stack, top, table, gap, key, shown, keyGap⟩ := site
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .headerBefore
  x_run code'
  x_run code'
  x_return
  exact result

set_option maxRecDepth 65536 in
/-- The bucket has no node with the hash. -/
private theorem missing (u4 : u 4 = r 4 - 24#64)
    (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r) (none : k ∉ ks.map name) :
    Leads p lib ⟨coreAMD64HeaderBeforeBase + 176#64, u, g, heap, fs⟩
      (Done ks name k h r f m fs) := by
  have code' := code .headerBefore
  x_run code' 145
  exact finish site code changes sg (by x_fact) (by x_fact) (by x_keeps) (.inl ⟨rfl, none⟩)

set_option maxRecDepth 65536 in
/-- The function compares the node `y` with the block hash. -/
private theorem visit {i : Nat} (order : ks = xs ++ y :: ys)
    (walk : Probing h (xs.getLastD (h + 16#64)) i k y r u) (u1 : u 1 = hashCode (name y))
    (go : name y ≠ k → ∀ v g, Probing h (xs.getLastD (h + 16#64)) i k y r v →
      Leads p lib ⟨coreAMD64HeaderBeforeBase + 64#64, v, g, heap, fs⟩
        (Done ks name k h r f m fs)) :
    Leads p lib ⟨coreAMD64HeaderBeforeBase + 99#64, u, g, heap, fs⟩
      (Done ks name k h r f m fs) := by
  have ⟨host, _, link, df, stack, top, table, gap, key, shown, keyGap⟩ := site
  have code' := code .headerBefore
  have here : y ∈ ks := by simp [order]
  have node := table.nodes y here
  have ⟨given, givenFixed⟩ := node.given.user
  have away := gap (y, 200) (by simp [tableParts, here])
  have hashes := hash_pairs key node.name
  have ⟨u4, u0, u8, u7, u9, u10, u11, kept⟩ := walk
  x_run code' 64
  refine leads_branch (fun eq => ?_) fun ne => ?_
  · x_run code' 64
    simp only [pair_same]
    refine leads_branch (fun first => ?_) fun other => ?_
    · x_run code' 64
      simp only [pair_same]
      refine leads_branch (fun second => ?_) fun other => ?_
      · exact finish site code changes sg (by x_fact) (by x_fact) (by x_keeps)
          (.inr ⟨xs, y, ys, order, (hashes.mpr ⟨first, second⟩).symm, rfl⟩)
      · refine go (fun same => other (hashes.mp same.symm).2) _ _ ?_
        constructor <;> x_fact
    · refine go (fun same => other (hashes.mp same.symm).1) _ _ ?_
      constructor <;> x_fact
  · refine go (fun same => ne (by rw [same])) _ _ ?_
    constructor <;> x_fact

omit sg in
set_option maxRecDepth 65536 in
/-- Another node `z` follows the node `y`. -/
private theorem step {z : Word} {i : Nat} (order : ks = xs ++ y :: z :: ys)
    (walk : Probing h (xs.getLastD (h + 16#64)) i k y r u) (small : i < n) {post : State → Prop}
    (stop : bucketOf n (name z) ≠ i → ∀ v g, v 4 = r 4 - 24#64 →
      Keeps [3, 5, 12, 13, 14, 15, 48] v r →
      Leads p lib ⟨coreAMD64HeaderBeforeBase + 176#64, v, g, heap, fs⟩ post)
    (go : bucketOf n (name z) = i → ∀ v g, Probing h y i k z r v → v 1 = hashCode (name z) →
      Leads p lib ⟨coreAMD64HeaderBeforeBase + 99#64, v, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64HeaderBeforeBase + 64#64, u, g, heap, fs⟩ post := by
  obtain ⟨host, _, link, df, stack, top, table, gap, key, shown, keyGap⟩ := site
  have code' := code .headerBefore
  have here : y ∈ ks := by simp [order]
  have next := (table.nodes y here).next
  have next : Owned (reads p) (writes p) 8 (y, 8) := next
  have away := gap (y, 200) (by simp [tableParts, here])
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have off := gap (h, 48) (by simp [tableParts])
  have count := table.count
  have chain := (table.row.chain.next order).2
  rw [List.headD_cons] at chain
  have mem : z ∈ ks := by simp [order]
  have node := table.nodes z mem
  have ⟨tail, tailFixed⟩ := node.tail.user
  have value := node.code
  have start : Owned (reads p) (writes p) 8 (z, 8) := node.next
  have live := host.live (a := z) (by region)
  have few := table.few
  have lt : bucketOf n (name z) < n := Nat.mod_lt _ table.some
  have divides := bucket_divides table.some few
  obtain ⟨u4, u0, u8, u7, u9, u10, u11, kept⟩ := walk
  x_run code' 99 176
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  x_run code' 99 176
  simp only [bucket_umod table.some few]
  refine leads_branch (fun same => ?_) fun other => ?_
  · x_run code' 99
    refine go ((ofNat_same (by omega) (by omega)).mp same.symm) _ _ ?_ ?_
    · constructor <;> x_fact
    · x_fact
  · exact stop (fun eq => other (by rw [eq])) _ _ (by x_fact) (by x_keeps)

set_option maxRecDepth 65536 in
/-- The node `y` does not match. The walk goes on behind it. -/
private theorem onward (order : ks = xs ++ y :: (mine ++ after))
    (inside : ∀ x ∈ mine, bucketOf n (name x) = bucketOf n k)
    (outside : ∀ x ∈ after, bucketOf n (name x) ≠ bucketOf n k)
    (none : ∀ x ∈ xs ++ [y], name x ≠ k)
    (walk : Probing h (xs.getLastD (h + 16#64)) (bucketOf n k) k y r u) :
    Leads p lib ⟨coreAMD64HeaderBeforeBase + 64#64, u, g, heap, fs⟩
      (Done ks name k h r f m fs) := by
  have lt : bucketOf n k < n := Nat.mod_lt _ site.table.some
  induction mine generalizing xs y u g with
  | nil =>
    rw [List.nil_append] at order
    have absent := absent order outside none
    cases after with
    | nil =>
      have ⟨host, _, link, df, stack, top, table, gap, key, shown, keyGap⟩ := site
      have code' := code .headerBefore
      have here : y ∈ ks := by simp [order]
      have next : Owned (reads p) (writes p) 8 (y, 8) := (table.nodes y here).next
      have away := gap (y, 200) (by simp [tableParts, here])
      have chain := (table.row.chain.next order).2
      rw [List.headD_nil] at chain
      obtain ⟨u4, u0, u8, u7, u9, u10, u11, kept⟩ := walk
      x_run code' 176
      exact missing site code changes sg (by x_fact) (by x_keeps) absent
    | cons z after =>
      exact step site code changes order walk lt
        (fun _ v g v4 kept => missing site code changes sg v4 kept absent)
        fun eq => absurd eq (outside z (.head _))
  | cons z mine ih =>
    rw [List.cons_append] at order
    refine step site code changes order walk lt
      (fun other => absurd (inside z (.head _)) other) fun _ v g walk v1 => ?_
    have order1 : ks = (xs ++ [y]) ++ z :: (mine ++ after) := by simp [order]
    have last : (xs ++ [y]).getLastD (h + 16#64) = y := by simp
    rw [← last] at walk
    refine visit site code changes sg order1 walk v1 fun other v g walk => ?_
    refine ih order1 (fun x mem => inside x (.tail _ mem)) (fun x mem => ?_) walk
    rcases List.mem_append.mp mem with mem | mem
    · exact none x mem
    · rwa [List.mem_singleton.mp mem]
end

set_option maxRecDepth 65536 in
/-- `_M_find_before_node` returns the word that leads to the node with the block hash at RDX
in the table RDI. RSI is its bucket and RCX its hash code. -/
theorem leads_headerBefore (site : BeforeSite p lib H h b n ks name k fs r m) (r7 : r 7 = h)
    (r6 : r 6 = BitVec.ofNat 64 (bucketOf n k)) (r1 : r 1 = hashCode k) :
    Leads p lib ⟨coreAMD64HeaderBeforeBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64HeaderBeforeBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        InFront (h + 16#64) ks name k (q 0)) := by
  have ⟨host, code, link, df, stack, top, table, gap, key, shown, keyGap⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .headerBefore
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have start := table.start
  have some := table.some
  have few := table.few
  have lt : bucketOf n k < n := Nat.mod_lt _ some
  obtain ⟨before, mine, after, order, inside, outside, first⟩ := table.row.bucket lt
  have array : Owned (reads p) (writes p) 8 (b, 8 * n) := table.array
  have place := shown_word array.toShown lt
  have away : Apart (r 4 - 24#64, 24) (b + BitVec.ofNat 64 (8 * bucketOf n k), 8) :=
    (gap (b, 8 * n) (by simp [tableParts])).mono_right (part_slice (by omega))
  have off := gap (h, 48) (by simp [tableParts])
  have index := shift_three (bucketOf n k)
  rcases mine with _ | ⟨y, mine⟩
  · rw [ite_eq_left rfl] at first
    have none : k ∉ ks.map name := fun mem => by
      obtain ⟨x, mem, same⟩ := List.mem_map.mp mem
      rw [order, List.append_nil] at mem
      exact outside x (by simpa using mem) (congrArg _ same)
    x_run code' 145
    exact finish site ‹_› (by region) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
      (.inl ⟨rfl, none⟩)
  · rw [ite_eq_right (List.cons_ne_nil _ _)] at first
    have order1 : ks = before ++ y :: (mine ++ after) := by simp [order]
    obtain ⟨front, q, mem, part⟩ := table.front order1
    have front : Owned (reads p) (writes p) 8 (before.getLastD (h + 16#64), 8) := front
    have frontAway := (gap q mem).mono_right part
    have live := host.live (a := before.getLastD (h + 16#64)) (by region)
    have value := (table.row.chain.next order1).1
    have node := table.nodes y (by simp [order1])
    have ⟨tail, tailFixed⟩ := node.tail.user
    have hash := node.code
    x_run code' 145
    refine leads_branch (fun zero => absurd zero live) fun _ => ?_
    x_run code' 99
    refine visit site ‹_› (by region) (by x_fact) order1 (i := bucketOf n k) ?_ (by x_fact)
      fun other v g walk => ?_
    · constructor <;> x_fact
    refine onward site ‹_› (by region) (by x_fact) order1 (fun x mem => inside x (.tail _ mem))
      (fun x mem => outside x (List.mem_append_right _ mem)) (fun x mem => ?_) walk
    rcases List.mem_append.mp mem with mem | mem
    · exact fun same => outside x (List.mem_append_left _ mem) (congrArg _ same)
    · rwa [List.mem_singleton.mp mem]

end BtcLean.Impl.ISA.X86.Chain
