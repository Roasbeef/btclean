import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Distinct
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Above
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Context
import BtcLean.Impl.ISA.X86.Chain.EntryAncestor
import BtcLean.Impl.ISA.X86.Chain.TreeNext

/-!
  # The search for a failed block below a header in `AcceptBlockHeader` of Core on x86-64

  The scripts of the previous block were perhaps not checked yet. In that case the function looks
  at the set of failed entries. For each one it takes the ancestor of the previous block at the
  same height and compares the addresses.

  Checked claims:
  * `accept_scan`: the function goes on to the acceptance only if the scripts of the previous
    block were checked or if no failed entry is in its branch.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log y z : Word}
  {xs ys : List Word} {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The registers and the local variables during the search. -/
def Scanning (c y : Word) (r u : Nat → Word) (heap : Memory) : Prop :=
  Ready c r u heap ∧ u 15 = y + 40#64 ∧ readLE heap (r 4 - 232#64) 8 = r 6 + 4#64

/-- The function goes on to the acceptance of the header. -/
def Cleared (p : Permissions) (H : Heap (UserData p)) (fs : Word) (x : BlockHeader) (c y : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  Scanning c y r v out ∧ Inside p H fs x R d [] r m out ∧ FreshState (user p) H (r 2) out

/-- The function has found the failed entry `z` in the branch, which RCX has. -/
def Spoiled (p : Permissions) (H : Heap (UserData p)) (fs : Word) (x : BlockHeader) (c y z : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  v 1 = z ∧ Cleared p H fs x c y R d r m v out

/-- The entry at a height belongs to the branch. -/
private theorem ancestor_mem {es : Branch} {h : Nat} (lt : h < es.length) :
    ∃ e ∈ es, (es.below h).tip = e.1 := by
  obtain ⟨e, tail, eq⟩ := List.exists_cons_of_length_pos (l := es.below h) (by
    rw [length_below lt]
    omega)
  exact ⟨e, List.mem_of_mem_drop (show e ∈ es.below h by simp [eq]), by rw [eq]; rfl⟩

/-- The function returns to the loop with the next node `z`. -/
private theorem scan_next (site : Site p (user p) lib H P genesis I x fs a c cost r m)
    (all : stackOf r ∈ R) (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q)
    (split : I.failed.list = xs ++ z :: ys)
    (u2 : u 2 = z) (state : Cleared p H fs x c y R d r m u heap)
    (s4 : readLE heap (r 4 - 224#64) 8 = c + 3272#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1488#64, u, g, heap, fs⟩
      (Reached (if ys = [] then coreAMD64AcceptBlockHeaderBase + 240#64
        else coreAMD64AcceptBlockHeaderBase + 1512#64) fs fun v out =>
          v 2 = ys.headD (c + 3272#64) ∧ Cleared p H fs x c y R d r m v out ∧
            readLE out (r 4 - 224#64) 8 = c + 3272#64) := by
  obtain ⟨⟨⟨u4, u5, u3, u12, u13, u14, df, s2, s8⟩, u15, s1⟩, now, fresh⟩ := state
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [subLiteral] at s1 s2 s4 s8
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 240#64, 8)] heap out ∧
    readLE out (r 4 - 240#64) 8 = 4209352#64) ⟨by region, by x_fact⟩ ?_
  clear code'
  rintro old ⟨push, back⟩
  obtain ⟨now, stay, locals⟩ := now.pushed site all (changes_parts push (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  have index := now.index site gap
  simp only [subLiteral] at back locals
  have s1 : readLE old (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE old (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s4 : readLE old (r 4 + 18446744073709551392#64) 8 = c + 3272#64 := by x_fact
  have s8 : readLE old (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  have code := now.frame.code
  have nodup := index.failed.nodup
  have header : Owned (reads p) (writes p) 8 (c + 3272#64, 40) := index.failed.object
  have live : c + 3272#64 ≠ 0#64 := fun zero => null (by
    simpa [zero] using (header.read.2 0 (show 0 < 40 by decide)).2)
  x_call (leads_treeNext code.index (tree := index.failed.tree) (nodup := nodup)
    (shown := index.failed.shown) (live := live) (split := split)) with q out changes result
  have s1 : readLE out (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE out (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s4 : readLE out (r 4 + 18446744073709551392#64) 8 = c + 3272#64 := by x_fact
  have s8 : readLE out (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  obtain ⟨now, stay, _⟩ := now.pushed site all (changes_parts changes (by simp))
  have fresh := now.fresh site fresh stay
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 240 1512
  cases ys with
  | nil =>
    refine leads_branch (fun _ => ?_) fun other => absurd rfl other
    refine .done ⟨rfl, rfl, ?_, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, now, fresh⟩, ?_⟩
    all_goals x_fact
  | cons z' ys =>
    refine leads_branch (fun same => ?_) fun _ => ?_
    · exact absurd (by rw [split]; simp [← show c + 3272#64 = z' from same])
        (List.nodup_cons.mp nodup).1
    · refine .done ⟨by rfl, rfl, ?_, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, now, fresh⟩,
        ?_⟩
      all_goals x_fact

/-- The outcomes of the search. -/
def ScanResult (p : Permissions) (H : Heap (UserData p)) (fs : Word) (I : HeaderIndex)
    (x : BlockHeader) (c y : Word) (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory)
    (s : State) : Prop :=
  (∀ n ∈ I.failed.list, ∀ e ∈ I.branch y, e.1 ≠ I.failedKey n) ∧
      Reached (coreAMD64AcceptBlockHeaderBase + 240#64) fs (Cleared p H fs x c y R d r m) s ∨
    ∃ n ∈ I.failed.list, ∃ e ∈ I.branch y, e.1 = I.failedKey n ∧
      Reached (coreAMD64AcceptBlockHeaderBase + 1560#64) fs
        (Spoiled p H fs x c y (I.failedKey n) R d r m) s

section
variable (site : Site p (user p) lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
  (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (mem : y ∈ I.nodes)

include site all gap mem

set_option maxRecDepth 65536 in
/-- The function compares one failed entry with the ancestor at its height. -/
private theorem scan_one (inside : z ∈ I.failed.list)
    (next : ∀ v g out, v 2 = z → Cleared p H fs x c y R d r m v out →
      readLE out (r 4 - 224#64) 8 = c + 3272#64 → (∀ e ∈ I.branch y, e.1 ≠ I.failedKey z) →
      Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1488#64, v, g, out, fs⟩
        (ScanResult p H fs I x c y R d r m))
    (u2 : u 2 = z) (state : Cleared p H fs x c y R d r m u heap)
    (s4 : readLE heap (r 4 - 224#64) 8 = c + 3272#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1512#64, u, g, heap, fs⟩
      (ScanResult p H fs I x c y R d r m) := by
  obtain ⟨⟨⟨u4, u5, u3, u12, u13, u14, df, s2, s8⟩, u15, s1⟩, now, fresh⟩ := state
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have index := now.index site gap
  obtain ⟨w, node, key, _⟩ := index.marked z inside
  have own : Owned (reads p) (writes p) 8 (z, 40) := index.failed.own z inside
  have holds := index.failed.holds z inside
  have entry := (index.entries w node).1
  have ⟨links, linksFixed⟩ := entry.links.user
  have height := entry.height
  have low := entry.small
  have code' := now.frame.code.index .acceptBlockHeader
  rw [key] at holds
  have offEntry : Apart (stackOf r) (w, 200) :=
    gap _ all _ (I.table_part (by simp [tableParts, node]))
  have offNode : Apart (stackOf r) (z, 40) := gap _ all _ (I.failed_part (by
    simp [HeaderIndex.failures, setParts, inside]))
  simp only [BitVec.add_assoc, addLiterals] at links height
  simp only [subLiteral] at s1 s2 s4 s8
  x_run code'
  refine leads_pause (known := fun out => ∃ mid, Changes [(r 4 - 232#64, 64)] heap mid ∧
    Changes [(r 4 - 240#64, 8)] mid out ∧ readLE mid (r 4 - 232#64) 8 = r 6 + 4#64 ∧
    readLE mid (r 4 - 208#64) 8 = w + 40#64 ∧ readLE mid (r 4 - 216#64) 8 = z ∧
    readLE mid (r 4 - 224#64) 8 = c + 3272#64 ∧ readLE mid (r 4 - 192#64) 8 = r 2 ∧
    readLE mid (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 ∧
    readLE out (r 4 - 240#64) 8 = 4209397#64)
    ⟨storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551400#64) z)
      (r 4 + 18446744073709551408#64) (w + 40#64), by region, ?_, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · generalize storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551400#64) z)
      (r 4 + 18446744073709551408#64) (w + 40#64) = mid
    region
  clear code'
  rintro old ⟨mid, stores, push, s1, s5, s6, s4, s2, s8, back⟩
  obtain ⟨_, now, stay⟩ := now.stored site all stores
  have fresh := now.fresh site fresh stay
  obtain ⟨now, stay, locals⟩ := now.pushed site all (changes_parts push (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  have index := now.index site gap
  have height := (index.entries w node).1.height
  simp only [subLiteral] at s1 s2 s4 s5 s6 s8 back locals
  have s1 : readLE old (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE old (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s4 : readLE old (r 4 + 18446744073709551392#64) 8 = c + 3272#64 := by x_fact
  have s5 : readLE old (r 4 + 18446744073709551408#64) 8 = w + 40#64 := by x_fact
  have s6 : readLE old (r 4 + 18446744073709551400#64) 8 = z := by x_fact
  have s8 : readLE old (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  clear stores push locals
  have code := now.frame.code
  x_call (leads_entryAncestor (es := I.branch y) (h := (I.below w).length) site.host code.index
    code.checks.header (chain := index.entries y mem) (some := by simp [HeaderIndex.branch])
    (tip := by simp only [↓readPut]; rfl) (target := by simp only [↓readPut]; simp) (low := low))
    with q out changes result
  have s1 : readLE out (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE out (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s4 : readLE out (r 4 + 18446744073709551392#64) 8 = c + 3272#64 := by x_fact
  have s5 : readLE out (r 4 + 18446744073709551408#64) 8 = w + 40#64 := by x_fact
  have s6 : readLE out (r 4 + 18446744073709551400#64) 8 = z := by x_fact
  have s8 : readLE out (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  obtain ⟨now, stay, _⟩ := now.pushed site all (changes_parts changes (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 1488 1560
  refine leads_branch (fun same => ?_) fun other => ?_
  · have lt : (I.below w).length < (I.branch y).length := by
      by_contra high
      rw [ite_eq_right high] at same
      exact null (by simpa [same] using (links.read.2 0 (show 0 < 28 by decide)).2)
    rw [ite_eq_left lt] at same
    obtain ⟨e, inBranch, tip⟩ := ancestor_mem lt
    refine .done (.inr ⟨z, inside, e, inBranch, by rw [key, same, tip], rfl, rfl, ?_,
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, now, fresh⟩)
    · rw [key]
      x_fact
    all_goals x_fact
  · refine next _ _ _ ?_ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, now, fresh⟩ ?_ ?_
    rotate_right
    · intro e inBranch same
      have ⟨lt, tip⟩ := (index.entries y mem).found inBranch
        (h := (I.below w).length) (by rw [same, key]; exact height) low
      exact other (by rw [ite_eq_left lt, tip, same, key])
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The rest of the loop. -/
private theorem scan_rest (split : I.failed.list = xs ++ z :: ys)
    (seen : ∀ n ∈ xs, ∀ e ∈ I.branch y, e.1 ≠ I.failedKey n) (u2 : u 2 = z)
    (state : Cleared p H fs x c y R d r m u heap)
    (s4 : readLE heap (r 4 - 224#64) 8 = c + 3272#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1512#64, u, g, heap, fs⟩
      (ScanResult p H fs I x c y R d r m) := by
  have extend (new : ∀ e ∈ I.branch y, e.1 ≠ I.failedKey z) :
      ∀ n ∈ xs ++ [z], ∀ e ∈ I.branch y, e.1 ≠ I.failedKey n := fun n mem =>
    (List.mem_append.mp mem).elim (seen n) fun mem => List.mem_singleton.mp mem ▸ new
  induction ys generalizing xs z u g heap with
  | nil =>
    refine scan_one site all gap mem (by simp [split]) (fun v g out v2 state s4 new => ?_) u2
      state s4
    refine from_there (scan_next site all gap split v2 state s4) ?_
    rintro v g out ⟨_, state, _⟩
    exact .done (.inl ⟨split ▸ extend new, rfl, rfl, state⟩)
  | cons z' ys ih =>
    refine scan_one site all gap mem (by simp [split]) (fun v g out v2 state s4 new => ?_) u2
      state s4
    refine from_there (scan_next site all gap split v2 state s4) ?_
    rintro v g out ⟨v2, state, s4⟩
    exact ih (xs := xs ++ [z]) (by simp [split]) (extend new) v2 state s4 fun new' n mem =>
      (List.mem_append.mp mem).elim (extend new n) fun mem => List.mem_singleton.mp mem ▸ new'

set_option maxRecDepth 65536 in
/-- The loop starts with the first node of the set. -/
private theorem scan_start (state : Cleared p H fs x c y R d r m u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1453#64, u, g, heap, fs⟩
      (ScanResult p H fs I x c y R d r m) := by
  obtain ⟨⟨⟨u4, u5, u3, u12, u13, u14, df, s2, s8⟩, u15, s1⟩, now, fresh⟩ := state
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have index := now.index site gap
  have header : Owned (reads p) (writes p) 8 (c + 3272#64, 40) := index.failed.object
  have first := index.failed.tree.first
  have offSet : Apart (stackOf r) (c + 3272#64, 40) := gap _ all _ (I.failed_part (by
    simp [HeaderIndex.failures, setParts]))
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [BitVec.add_assoc, addLiterals] at first
  simp only [subLiteral] at s1 s2 s8
  x_run code' 240 1512
  refine leads_pause (known := fun out => Changes [(r 4 - 232#64, 64)] heap out ∧
    readLE out (r 4 - 232#64) 8 = r 6 + 4#64 ∧ readLE out (r 4 - 224#64) 8 = c + 3272#64 ∧
    readLE out (r 4 - 192#64) 8 = r 2 ∧
    readLE out (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code'
  rintro out ⟨stores, s1, s4, s2, s8⟩
  obtain ⟨_, now, stay⟩ := now.stored site all stores
  have fresh := now.fresh site fresh stay
  have nodup := index.failed.nodup
  cases list : I.failed.list with
  | nil =>
    refine leads_branch (fun _ => ?_) fun other => absurd (by simp) other
    have code' := now.frame.code.index .acceptBlockHeader
    x_run code' 240
    refine .done (.inl ⟨by simp [list], rfl, rfl,
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s2, s8⟩, ?_, s1⟩, now, fresh⟩)
    all_goals x_fact
  | cons z ys =>
    refine leads_branch (fun same => ?_) fun _ => ?_
    · exact absurd (by rw [list]; simp [← show z = c + 3272#64 from same])
        (List.nodup_cons.mp nodup).1
    · refine scan_rest site all gap mem (xs := []) (z := z) (ys := ys) list (by simp) ?_
        ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s2, s8⟩, ?_, s1⟩, now, fresh⟩ s4
      · x_fact
        rfl
      all_goals x_fact

/-- The scripts of the block in the node `y` were checked. -/
def Settled (m : Memory) (y : Word) : Prop := 4 < (readLE m (y + 128#64) 4 &&& 7#64).toNat

set_option maxRecDepth 65536 in
/-- The function looks for a failed block below the header. -/
theorem accept_scan (good : readLE m (y + 128#64) 4 &&& 96#64 = 0#64)
    (state : Extending p H fs x c y R d r m u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1430#64, u, g, heap, fs⟩ fun s =>
      Settled m y ∧ Reached (coreAMD64AcceptBlockHeaderBase + 240#64) fs
          (Cleared p H fs x c y R d r m) s ∨
        ¬Settled m y ∧ ScanResult p H fs I x c y R d r m s := by
  obtain ⟨ready, u9, u15, s1, now, fresh⟩ := state
  have ⟨u4, u5, u3, u12, u13, u14, df, s2, s8⟩ := ready
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have own : Owned (reads p) (writes p) 4 (y + 128#64, 4) := site.index.status _ mem
  have node : Copy m heap y y 200 := now.texts.step.copy (site.index.table.live _ mem)
    fun s inside => gap s inside _ (I.table_part (by simp [tableParts, mem]))
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 1453
  refine leads_branch (fun _ => ?_) fun bad => ?_
  · have same : (BitVec.setWidth 32 (readLE m (y + 128#64) 4) &&& 7#32).toNat =
        (readLE m (y + 128#64) 4 &&& 7#64).toNat := by
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [show 7 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, show 7 % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      omega
    x_run code' 240 1453
    rw [same]
    refine leads_branch (fun settled => ?_) fun open_ => ?_
    · refine .done (.inl ⟨settled, rfl, rfl,
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s2, s8⟩, ?_, s1⟩, now, fresh⟩)
      all_goals x_fact
    · refine (scan_start site all gap mem ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s2, s8⟩, ?_, s1⟩, now,
        fresh⟩).mono fun s done => .inr ⟨open_, done⟩
      all_goals x_fact
  · have value := (status_byte m (y + 128#64) (f := 96) (by decide)).mpr good
    exact absurd (by simpa [readLE] using value) bad

end

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
