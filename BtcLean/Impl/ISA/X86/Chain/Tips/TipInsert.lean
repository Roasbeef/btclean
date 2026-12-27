import BtcLean.Impl.ISA.RV64.Chain.Tips.TipJoined
import BtcLean.Impl.ISA.X86.Chain.EntryInsert
import BtcLean.Impl.ISA.X86.Chain.Tips.TipCover
import BtcLean.Impl.ISA.X86.Chain.Tips.TipPlace

/-!
  # The insertion of a candidate tip in Core on x86-64

  Checked claims:
  * `leads_tipInsert`: `insert` adds an entry to the set of candidate tips. The set stays in the
    order of work, arrival and address. If the set has the entry, it stays as it is.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (NodesAt Ranks SetHeader Shape Side Since TipAdded TipSearch
  TipSpot changes_copy changes_frozen copy_head copy_keep copy_trans fixed_copy flag granted_own links
  movable_cons node_part setParts side_copied tip_joined tip_number tip_ready unused_grant
  used_part Movable)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h fs k x y b : Word}
  {t : Shape} {key : Word → Word} {R : Ranks} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {xs ys : List Word}

/-- What the function may change. -/
abbrev tipInsertParts (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4184#64, 4184) :: setParts h t.list

/-- The saved registers. -/
private def AddSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  ChainCode p heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
private theorem AddSaved.copied {mid : Memory} (saved : AddSaved p fs r m mid)
    (host : Host p lib fs) (same : Frozen (user p) mid heap)
    (frame : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) : AddSaved p fs r m heap := by
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem add_exit (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)) (top : Shown (reads p) 8 (r 4, 8))
    (saved : AddSaved p fs r m heap) (u4 : u 4 = r 4 - 72#64) (df : Forward u)
    (added : TipAdded (user p) H h t key R k (tipInsertParts h t r) m heap) :
    Leads p lib ⟨coreAMD64TipInsertBase + 116#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64TipInsertBase, r, f, m, fs⟩ (tipInsertParts h t r) fun _ fin =>
        TipAdded (user p) H h t key R k (tipInsertParts h t r) m fin) := by
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipInsert
  x_run code'
  x_run code'
  have ⟨_, _, _, _, _, _, total⟩ := added
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) total.keeps added

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem add_node (host : Host p lib fs) (cover : TipCover p lib H)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)) (top : Shown (reads p) 8 (r 4, 8))
    (saved : AddSaved p fs r m heap) (first : Since H [] [(r 4 - 4184#64, 4184)] 0 m heap)
    (site : TipSearch (user p) H (r 4 - 4184#64, 4192) h t key R k (r 6) heap)
    (named : H.Owned m (r 6) 8) (room : ∃ k, H.room m (k + 1))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (count : readLE heap (h + 32#64) 8 = BitVec.ofNat 64 t.list.length)
    (spot : TipSpot R t h key k y b xs ys heap) (object : h = r 7 + 8#64)
    (u4 : u 4 = r 4 - 72#64) (u5 : u 5 = y) (u3 : u 3 = r 7) (u12 : u 12 = r 6)
    (u14 : (u 14).setWidth 32 = b.setWidth 32) (u15 : u 15 = h) (df : Forward u) :
    Leads p lib ⟨coreAMD64TipInsertBase + 68#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64TipInsertBase, r, f, m, fs⟩ (tipInsertParts h t r) fun _ fin =>
        TipAdded (user p) H h t key R k (tipInsertParts h t r) m fin) := by
  subst object
  have place : r 7 + 8#64 + 32#64 = r 7 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨code, _⟩ := saved
  have gap := site.gap
  have shown : Shown (reads p) 8 (r 6, 8) := site.shown
  have away := site.clear
  have own : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := site.nodes.object
  have objectGap : Apart (r 4 - 4184#64, 4192) (r 7 + 8#64, 40) := gap _ (.head _)
  have low : Part (r 4 + 18446744073709551536#64 - 4096#64, 4104) (r 4 - 4184#64, 4192) := by region
  have code' := code.chain .tipInsert
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
    readLE e (r 4 - 80#64) 8 = 4377966#64) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e0 ⟨push, ret⟩
  have pushed : Changes [(r 4 - 4184#64, 4192)] heap e0 :=
    push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have same0 : Frozen (user p) heap e0 :=
    changes_frozen (p := user p) push (by simpa using by region)
  replace saved := saved.copied host same0 (changes_copy push (by simpa using by region))
  replace count : readLE e0 (r 7 + 40#64) 8 = BitVec.ofNat 64 t.list.length := by
    rw [← count, place]
    have copy : Copy heap e0 (r 7 + 40#64) (r 7 + 40#64) 8 :=
      changes_copy push (by simpa using by region)
    x_fact
  have wide : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have second : Since H [] [(r 4 - 4184#64, 4184)] 0 heap e0 :=
    .changes (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      (List.forall_mem_singleton.mpr (used_part site.taken wide))
  replace first := first.trans second (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  replace spot : TipSpot R t (r 7 + 8#64) key k y b xs ys e0 := by
    obtain ⟨order, before, after, side⟩ := spot
    exact ⟨order, before, after, side_copied side order fun x mem => changes_copy pushed
      (List.forall_mem_singleton.mpr (gap _ (node_part mem)))⟩
  replace site := site.changed pushed
  have nodes := site.nodes
  have ⟨code, _⟩ := saved
  have value := site.value
  have taken : H.Owned e0 (r 4 + 18446744073709551536#64 - 4096#64) 4104 := used_part site.taken low
  clear push pushed
  x_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room.imp fun _ all => first.room _ all)) with q out same1 kept1 grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have ownNode : Owned (reads p) (writes p) 16 (a, 40) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  replace grant := grant_wider grant (S := [(r 4 + 18446744073709551536#64 - 4096#64, 4104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have step := Since.grant grant
  have value1 : readLE out (r 6) 8 = k := by
    have copy : Copy e0 out (r 6) (r 6) 8 := step.copy (first.owned named)
      (List.forall_mem_singleton.mpr (away.mono low))
    x_fact
  have stackNode : Apart (r 4 + 18446744073709551536#64 - 4096#64, 4104) (a, 40) :=
    (fresh.apart taken).symm
  have code' := code.chain .tipInsert
  x_run code'
  refine leads_pause (known := fun e => ∃ mid, Changes [(a + 32#64, 8)] out mid ∧
    readLE mid (a + 32#64) 8 = k ∧ Changes [(r 4 - 80#64, 8)] mid e ∧
    readLE e (r 4 - 80#64) 8 = 4377994#64 ∧ ChainCode p e ∧ Frozen (user p) e0 e)
    ⟨Btcd.RiscV.storeLE 8 out (a + 32#64) k, by region, by x_fact,
      changes_store (fun _ _ => rfl) (by region) (.head _) _, by x_fact, code, same1⟩ ?_
  clear code code' same1
  rintro e ⟨mid, stores, value2, push, ret, code, same⟩
  have clearLow := fun q mem => (gap q mem).mono low
  obtain ⟨movable, tree, side⟩ := tip_ready nodes clearLow taken grant stores spot
  have order := spot.1
  have still (b : Word) (mem : b ∈ (r 7 + 8#64) :: t.list) : Copy mid e b b 32 := by
    refine changes_copy push (List.forall_mem_singleton.mpr
      (((gap (b, 40) ?_).mono (by region)).mono_right (.head (by decide))))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact node_part mem
  replace tree := tree.copied (still _ (.head _)) fun x mem => still x (.tail _ mem)
  replace side := side_copied side order fun x mem => changes_copy push
    (List.forall_mem_singleton.mpr ((gap _ (node_part mem)).mono (by region)))
  rw [Side] at side
  have edi : BitVec.setWidth 64 (BitVec.setWidth 32 (u 14)) = b := by
    rw [u14]
    rcases side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  x_call (leads_graft (t := t) (h := r 7 + 8#64) (x := a) (xs := xs) (ys := ys) cover.trees
    (place := by simp only [↓readPut, edi]; exact side)) with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  replace linked : Changes ((r 4 + 18446744073709551536#64 - 4096#64, 4104) ::
      (a :: (r 7 + 8#64) :: t.list).map links) mid fin :=
    (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        fun q mem => ⟨q, .tail _ mem, .refl⟩⟩))
  have number := tip_number nodes clearLow grant stores linked
  rw [place] at number
  have code' := code.chain .tipInsert
  x_run code' 116
  refine leads_pause (known := fun e => Changes [(r 7 + 8#64 + 32#64, 8)] fin e ∧
    Frozen (user p) e0 e ∧ readLE e (r 7 + 40#64) 8 = BitVec.ofNat 64 (t.list.length + 1))
    ⟨by region, same, ?_⟩ ?_
  · rw [BitVec.ofNat_add]
    x_fact
  clear code code' same
  rintro last ⟨counted, same, count1⟩
  obtain ⟨added, total⟩ := tip_joined (S := tipInsertParts (r 7 + 8#64) t r)
    (first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)) nodes clearLow taken sorted
      spot grant stores value2 linked counted tree' order' (by rwa [place])
        (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩, fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)
  have area : Part (r 4 - 64#64, 72) (r 4 - 4184#64, 4192) := by region
  replace saved := saved.copied host same (total.copy (used_part site.taken area)
    (List.forall_mem_cons.mpr ⟨by region, fun q mem => ((gap q mem).mono area).symm⟩))
  exact add_exit host link stack top saved (by x_fact) (by x_fact) added

set_option maxRecDepth 65536 in
/-- `insert` adds the entry with its address at RSI to the set at RDI. -/
theorem leads_tipInsert {a sp : Word} (host : Host p lib fs) (code : ChainCode p m)
    (cover : TipCover p lib H) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)) (top : Shown (reads p) 8 (r 4, 8))
    (site : TipSearch (user p) H (sp - 4184#64, 4192) h t key R k a m) (named : H.Owned m a 8)
    (room : ∃ k, H.room m (k + 1)) (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (count : readLE m (h + 32#64) 8 = BitVec.ofNat 64 t.list.length) (r4 : r 4 = sp)
    (r7 : r 7 + 8#64 = h) (r6 : r 6 = a) :
    Leads p lib ⟨coreAMD64TipInsertBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64TipInsertBase, r, f, m, fs⟩ (tipInsertParts h t r) fun _ fin =>
        TipAdded (user p) H h t key R k (tipInsertParts h t r) m fin) := by
  subst r4 r7 r6
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have stackTaken := site.taken
  have shown : Shown (reads p) 8 (r 6, 8) := site.shown
  have away := site.clear
  have value := site.value
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := site.nodes.object
  have code' := code.chain .tipInsert
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 80)] m e ∧
    AddSaved p fs r m e ∧ readLE e (r 4 - 80#64) 8 = 4377933#64) ⟨by region, ⟨code, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact⟩ ?_
  clear code code'
  rintro e1 ⟨step, saved, ret⟩
  have wide : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have all : Changes [(r 4 - 4184#64, 4184)] m e1 :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  replace site := site.changed (all.parts (List.forall_mem_singleton.mpr ⟨_, .head _, wide⟩))
  have low : Part (r 4 + 18446744073709551536#64 - 152#64, 152) (r 4 - 4184#64, 4192) := by region
  have code := saved.1
  clear step
  x_call (leads_tipPlace (site := site.part low) (sorted := sorted)) host code with q e2 step placed
  have more : Changes [(r 4 - 4184#64, 4184)] e1 e2 :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  replace site := site.changed (more.parts (List.forall_mem_singleton.mpr ⟨_, .head _, wide⟩))
  replace saved := saved.copied host (changes_frozen (p := user p) step (by simpa using by region))
    (changes_copy step (by simpa using by region))
  replace all := all.trans more
  have first : Since H [] [(r 4 - 4184#64, 4184)] 0 m e2 :=
    .changes all (List.forall_mem_singleton.mpr (used_part stackTaken wide))
  have number : Copy m e2 (r 7 + 8#64 + 32#64) (r 7 + 8#64 + 32#64) 8 :=
    changes_copy all (List.forall_mem_singleton.mpr
      (((site.gap _ (.head _)).mono wide).mono_right (by region)))
  replace count : readLE e2 (r 7 + 8#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length := by
    rw [← count]
    x_fact
  clear step more low ret
  have code' := saved.1.chain .tipInsert
  rcases placed with ⟨none, mem, same⟩ | ⟨q0, some, b, xs, ys, spot⟩
  · x_run code' 63 116 160
    x_run code' 116
    exact add_exit host link stack top saved (by x_fact) (by x_fact)
      ⟨t, key, .inl ⟨List.mem_map.mpr ⟨_, mem, same⟩, rfl, rfl⟩, site.nodes, sorted, count,
        (first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide)⟩
  · have ⟨order, before, after, side⟩ := spot
    x_run code' 63 116 160
    refine leads_branch (fun none => absurd none some) fun _ => ?_
    have next (w : Nat → Word) (g : Flags) (heap : Memory) (saved : AddSaved p fs r m heap)
        (first : Since H [] [(r 4 - 4184#64, 4184)] 0 m heap)
        (site : TipSearch (user p) H (r 4 - 4184#64, 4192) (r 7 + 8#64) t key R k (r 6) heap)
        (count : readLE heap (r 7 + 8#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length)
        (spot : TipSpot R t (r 7 + 8#64) key k (q 2) b xs ys heap) (w4 : w 4 = r 4 - 72#64)
        (w5 : w 5 = q 2) (w3 : w 3 = r 7) (w12 : w 12 = r 6)
        (w14 : (w 14).setWidth 32 = b.setWidth 32) (w15 : w 15 = r 7 + 8#64) (df : Forward w) :
        Leads p lib ⟨coreAMD64TipInsertBase + 68#64, w, g, heap, fs⟩
          (Handed H ⟨coreAMD64TipInsertBase, r, f, m, fs⟩ (tipInsertParts (r 7 + 8#64) t r)
            fun _ fin => TipAdded (user p) H (r 7 + 8#64) t key R k
              (tipInsertParts (r 7 + 8#64) t r) m fin) :=
      add_node host cover link stack top saved first site named room sorted count spot rfl w4 w5 w3
        w12 w14 w15 df
    have code' := saved.1.chain .tipInsert
    x_run code' 68 176
    x_run code' 68 181
    by_cases other : q 2 = r 7 + 8#64
    · have flag : b = 1#64 := by
        rcases side with ⟨b1, _⟩ | ⟨_, last, _⟩
        · exact b1
        · have mem : r 7 + 8#64 ∈ t.list := by
            rw [order, ← other]
            exact List.mem_append_left _ (List.mem_of_getLast? last)
          exact absurd mem (List.nodup_cons.mp site.nodes.nodup).1
      subst flag
      refine leads_branch (fun _ => ?_) fun ne => absurd other ne
      exact next _ _ _ saved first site count spot (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_fact)
    · have ⟨mem, sides⟩ : q 2 ∈ t.list ∧
          (b = 1#64 ∧ R.Less k (key (q 2)) ∨ b = 0#64 ∧ ¬R.Less k (key (q 2))) := by
        rw [order]
        rcases side with ⟨b1, ⟨_, same⟩ | ⟨head, _⟩⟩ | ⟨b0, last, _⟩
        · exact absurd same other
        · have mem := List.mem_of_mem_head? head
          exact ⟨List.mem_append_right _ mem, .inl ⟨b1, after _ mem⟩⟩
        · have mem := List.mem_of_getLast? last
          exact ⟨List.mem_append_left _ mem, .inr ⟨b0, R.less_asymm (before _ mem)⟩⟩
      refine leads_branch (fun same => absurd same other) fun _ => ?_
      have own : Owned (reads p) (writes p) 8 (q 2, 40) := site.nodes.own _ mem
      have name := site.nodes.holds _ mem
      have value2 := site.value
      x_run code'
      refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] e2 e ∧
        readLE e (r 4 - 80#64) 8 = 4378085#64) ⟨by region, by x_fact⟩ ?_
      clear code' value2
      rintro e3 ⟨push, ret⟩
      have small : Part (r 4 - 168#64, 96) (r 4 - 4184#64, 4184) := by region
      replace push : Changes [(r 4 - 168#64, 96)] e2 e3 :=
        push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
      have saved3 := saved.copied host (changes_frozen (p := user p) push
        (by simpa using by region)) (changes_copy push (by simpa using by region))
      have code := saved3.1
      have site3 := site.changed (push.parts (List.forall_mem_singleton.mpr
        ⟨_, .head _, small.trans wide⟩))
      have far := (site3.far _ mem).mono (small.trans wide)
      have away := site3.away.mono (small.trans wide)
      x_call (leads_rankCompare (one := site3.rank) (two := site3.ranks _ mem)) host code.header
        code.uint with v e4 step result
      replace step : Changes [(r 4 - 168#64, 96)] e2 e4 :=
        push.trans (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      have more : Changes [(r 4 - 4184#64, 4184)] e2 e4 :=
        step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, small⟩)
      clear code site3 saved3 push ret
      replace saved := saved.copied host (changes_frozen (p := user p) step
        (by simpa using by region)) (changes_copy step (by simpa using by region))
      have code' := saved.1.chain .tipInsert
      have copies (x : Word) (mem : x ∈ t.list) : Copy e2 e4 x x 40 :=
        changes_copy more (by simpa using (site.gap (x, 40) (node_part mem)).mono wide)
      have number : Copy e2 e4 (r 7 + 8#64 + 32#64) (r 7 + 8#64 + 32#64) 8 :=
        changes_copy more (List.forall_mem_singleton.mpr
          (((site.gap _ (.head _)).mono wide).mono_right (by region)))
      x_run code' 68
      exact next _ _ _ saved (.changes (all.trans more) (List.forall_mem_singleton.mpr
        (used_part stackTaken wide))) (site.changed (more.parts (List.forall_mem_singleton.mpr
          ⟨_, .head _, wide⟩))) (by rw [← count]; x_fact)
        ⟨order, before, after, side_copied side order copies⟩ (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by
          rcases sides with ⟨rfl, less⟩ | ⟨rfl, less⟩ <;> simp [↓readPut, result, less, flag])
        (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
