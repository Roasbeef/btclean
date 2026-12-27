import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowSite
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.HashPair
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.MoveRegisters
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.Moving
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The loop that moves the nodes to a larger header table in Core on x86-64

  Checked claims:
  * `leads_headerMove`: after the loop all nodes are in the new array.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {h b fs x : Word} {n : Nat} {ks done rest : List Word}
  {name : Word → Hash256} {m heap : Memory} {r u v : Nat → Word} {f g : Flags}

/-- The next node or the end of the loop. -/
private abbrev Onward (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (r : Nat → Word) (m : Memory) (fs : Word) (rest : List Word)
    (t : State) : Prop :=
  t.pc = (if rest = [] then coreAMD64HeaderRehashBase + 169#64
    else coreAMD64HeaderRehashBase + 122#64) ∧ t.fsBase = fs ∧
  MoveRegisters h b n r t.regs ∧
  ∃ done, Moving (user p) h b n ks name m done rest (t.regs 6) (t.regs 8) t.mem

private theorem onward (live : ∀ y ∈ rest, y ≠ 0#64) :
    (if rest.headD 0#64 = 0#64 then coreAMD64HeaderRehashBase + 169#64
      else coreAMD64HeaderRehashBase + 122#64) =
    if rest = [] then coreAMD64HeaderRehashBase + 169#64
      else coreAMD64HeaderRehashBase + 122#64 := by
  cases rest with
  | nil => rfl
  | cons y rest =>
    exact (ite_eq_right (live y (.head _))).trans (ite_eq_right (List.cons_ne_nil _ _)).symm

set_option maxRecDepth 65536 in
/-- The bucket of the node is empty. The node becomes the first one of the list. -/
private theorem step_empty (site : GrowSite p h b n ks name r m)
    (now : Moving (user p) h b n ks name m done (x :: rest) x (u 8) heap)
    (regs : MoveRegisters h b n r u)
    (empty : bucketWord heap b (bucketOf n (name x)) = 0#64) (u1 : u 1 = x)
    (u2 : u 2 = BitVec.ofNat 64 (bucketOf n (name x))) (u6 : u 6 = rest.headD 0#64)
    (u0 : u 0 = b + BitVec.ofNat 64 (8 * bucketOf n (name x))) :
    Leads p lib ⟨coreAMD64HeaderRehashBase + 232#64, u, g, heap, fs⟩
      (Onward p h b n ks name r m fs rest) := by
  have code := (site.code.frozen now.later)
  have code' := code .headerRehash
  have ⟨u4, u5, u3, u12, u9, u10, df, kept⟩ := regs
  have row := now.row
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ site.some
  have memL : h + 16#64 ∈ (h + 16#64) :: ks := .head _
  have memX : x ∈ (h + 16#64) :: ks := now.old (by simp)
  have place1 : Owned (reads p) (writes p) 8 _ := site.place (lt x)
  have next : Owned (reads p) (writes p) 8 (x, 8) := site.own memX
  have front : Owned (reads p) (writes p) 8 (h + 16#64, 8) := site.own memL
  have offX := site.away memX (lt x)
  have offL := site.away memL (lt x)
  have new := now.new site.toLinkSpace
  have once := now.once site.toLinkSpace
  have offLX := site.apart_links memL memX fun eq => new (eq ▸ .head _)
  have goes := onward fun y mem => site.live (List.mem_cons_of_mem _
    (now.perm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ mem))))
  have head := row.chain
  cases done with
  | nil =>
    have head : readLE heap (h + 16#64) 8 = 0#64 := head
    x_run code' 122 169 256
    x_run code' 122 169
    refine .done ⟨goes, rfl, ?_, [x], ?_⟩
    · constructor <;> dsimp only <;> x_fact
    simp only [↓readPut]
    refine now.step site.toLinkSpace
      (S := [(x, 8), (h + 16#64, 8), (b + BitVec.ofNat 64 (8 * bucketOf n (name x)), 8)])
      (changes_store (changes_store (changes_store .refl .refl (.head _) _) .refl (by simp) _)
        .refl (by simp) _) ?_ (.refl _) ?_ ?_
    · intro s inside
      rcases (by simpa using inside : _ ∨ _ ∨ _) with rfl | rfl | rfl
      · exact .inl ⟨x, memX, rfl, now.out site.toLinkSpace (by simp)⟩
      · exact .inl ⟨_, memL, rfl, now.out site.toLinkSpace (.head _)⟩
      · exact .inr ⟨_, lt x, rfl⟩
    · refine row.front (by simp) (by simp) (by simpa using site.live memL) empty ?_ ?_ (by simp)
        ?_ (by simp) fun i lt' ne _ => ?_
      · x_fact
      · x_fact
      · simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := site.between ne lt' (lt x)
        have gap2 := site.away memX lt'
        have gap3 := site.away memL lt'
        simp only [bucketWord]
        x_fact
    · intro y at_
      obtain rfl : x = y := by simpa using at_
      x_fact
  | cons y ys =>
    have head : readLE heap (h + 16#64) 8 = y := head.1
    have memY := now.old (y := y) (by simp)
    have some := site.live memY
    have place2 : Owned (reads p) (writes p) 8 _ := site.place (lt y)
    have index := shift_three (bucketOf n (name y))
    have u8 := now.first y rfl
    have lead := row.leader (a := y) rfl
    have differ : bucketOf n (name y) ≠ bucketOf n (name x) := fun eq =>
      site.live memL (lead.symm.trans ((congrArg _ eq).trans empty))
    have other := site.between differ (lt y) (lt x)
    have offX2 := site.away memX (lt y)
    have offL2 := site.away memL (lt y)
    x_run code' 122 169 256
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    x_run code' 122 169 256
    x_run code' 122 169
    rw [index]
    refine .done ⟨goes, rfl, ?_, x :: y :: ys, ?_⟩
    · constructor <;> dsimp only <;> x_fact
    simp only [↓readPut]
    refine now.step site.toLinkSpace
      (S := [(x, 8), (h + 16#64, 8), (b + BitVec.ofNat 64 (8 * bucketOf n (name x)), 8),
        (b + BitVec.ofNat 64 (8 * bucketOf n (name y)), 8)])
      (changes_store (changes_store (changes_store (changes_store .refl .refl (.head _) _) .refl
        (by simp) _) .refl (by simp) _) .refl (by simp) _) ?_ (.refl _) ?_ ?_
    · intro s inside
      rcases (by simpa using inside : _ ∨ _ ∨ _ ∨ _) with rfl | rfl | rfl | rfl
      · exact .inl ⟨x, memX, rfl, now.out site.toLinkSpace (by simp)⟩
      · exact .inl ⟨_, memL, rfl, now.out site.toLinkSpace (.head _)⟩
      · exact .inr ⟨_, lt x, rfl⟩
      · exact .inr ⟨_, lt y, rfl⟩
    · refine row.front (fun z _ => lt z) once (fun z at_ => site.live (now.old ?_)) empty ?_ ?_
        (fun z at_ => ?_) ?_ (fun z at_ => ?_) fun i lt' ne one => ?_
      · simp only [List.mem_cons] at at_ ⊢
        tauto
      · x_fact
      · x_fact
      · have memZ : z ∈ (h + 16#64) :: ks :=
          now.old (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ at_))
        have gap1 := site.apart_links memX memZ
          (fun eq => new (eq.symm ▸ List.mem_cons_of_mem _ at_))
        have gap2 := site.apart_links memL memZ (fun eq => (List.nodup_cons.mp once).1 (eq ▸ at_))
        have gap3 := site.away memZ (lt x)
        have gap4 := site.away memZ (lt y)
        x_fact
      · simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · obtain rfl : y = z := by simpa using at_
        simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := site.between ne lt' (lt x)
        have gap2 := site.between (one y rfl) lt' (lt y)
        have gap3 := site.away memX lt'
        have gap4 := site.away memL lt'
        simp only [bucketWord]
        x_fact
    · intro z at_
      obtain rfl : x = z := by simpa using at_
      x_fact

set_option maxRecDepth 65536 in
/-- The bucket of the node is not empty. The node becomes the first one of the bucket. -/
private theorem step_used (site : GrowSite p h b n ks name r m)
    (now : Moving (user p) h b n ks name m done (x :: rest) x (u 8) heap)
    (regs : MoveRegisters h b n r u)
    (used : bucketWord heap b (bucketOf n (name x)) ≠ 0#64) (u1 : u 1 = x)
    (u6 : u 6 = rest.headD 0#64) (u7 : u 7 = bucketWord heap b (bucketOf n (name x)))
    (u0 : u 0 = b + BitVec.ofNat 64 (8 * bucketOf n (name x))) :
    Leads p lib ⟨coreAMD64HeaderRehashBase + 152#64, u, g, heap, fs⟩
      (Onward p h b n ks name r m fs rest) := by
  have code := site.code.frozen now.later
  have code' := code .headerRehash
  have ⟨u4, u5, u3, u12, u9, u10, df, kept⟩ := regs
  have row := now.row
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ site.some
  have at_ := row.word_mem used (lt x)
  obtain ⟨a, e⟩ : ∃ a, readLE heap (b + BitVec.ofNat 64 (8 * bucketOf n (name x))) 8 = a :=
    ⟨_, rfl⟩
  simp only [bucketWord] at at_ used u7
  rw [e] at at_ used u7
  have in_ : a ∈ (h + 16#64) :: x :: done := by
    simp only [List.mem_cons] at at_ ⊢
    tauto
  have memA := now.old in_
  have memX : x ∈ (h + 16#64) :: ks := now.old (by simp)
  have place1 : Owned (reads p) (writes p) 8 _ := site.place (lt x)
  have next : Owned (reads p) (writes p) 8 (x, 8) := site.own memX
  have front : Owned (reads p) (writes p) 8 (a, 8) := site.own memA
  have offX := site.away memX (lt x)
  have offA := site.away memA (lt x)
  have new := now.new site.toLinkSpace
  have once := now.once site.toLinkSpace
  have offAX := site.apart_links memA memX fun eq => new (eq ▸ at_)
  have goes := onward fun y mem => site.live (List.mem_cons_of_mem _
    (now.perm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ mem))))
  have olds (z : Word) (mem : z ∈ (h + 16#64) :: done) : z ∈ (h + 16#64) :: ks := by
    refine now.old ?_
    simp only [List.mem_cons] at mem ⊢
    tauto
  x_run code' 122 169
  have words (i : Nat) (lt' : i < n) : bucketWord
      (storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) b i = bucketWord heap b i := by
    have gap1 := site.away memX lt'
    have gap2 := site.away memA lt'
    simp only [bucketWord]
    x_fact
  obtain ⟨done', perm, row'⟩ := row.into (x := x)
    (heap := storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) (fun z _ => lt z) once
    (by simp only [bucketWord]; rw [e]; exact used) (lt x)
    (by simp only [bucketWord]; rw [e]; x_fact) (by simp only [bucketWord]; rw [e]; x_fact)
    (fun z at_ ne => by
      simp only [bucketWord] at ne
      rw [e] at ne
      have gap1 := site.apart_links memX (olds z at_) fun eq => new (eq ▸ at_)
      have gap2 := site.apart_links memA (olds z at_) ne.symm
      x_fact)
    words
  refine .done ⟨goes, rfl, ?_, done', ?_⟩
  · constructor <;> dsimp only <;> x_fact
  simp only [↓readPut]
  refine now.step site.toLinkSpace (S := [(x, 8), (a, 8)])
    (changes_store (changes_store .refl .refl (.head _) _) .refl (by simp) _) ?_ perm row' ?_
  · intro s inside
    rcases (by simpa using inside : _ ∨ _) with rfl | rfl
    · exact .inl ⟨x, memX, rfl, now.out site.toLinkSpace (by simp)⟩
    · exact .inl ⟨_, memA, rfl, now.out site.toLinkSpace in_⟩
  · intro z top
    obtain ⟨y, one, same⟩ := row.led once (site.live (.head _)) (lt z)
      ((words _ (lt z)).symm.trans (row'.leader top))
    exact (now.first y one).trans (congrArg _ same)

set_option maxRecDepth 65536 in
/-- One node. -/
private theorem step (site : GrowSite p h b n ks name r m) (regs : MoveRegisters h b n r u)
    (now : Moving (user p) h b n ks name m done (x :: rest) (u 6) (u 8) heap) :
    Leads p lib ⟨coreAMD64HeaderRehashBase + 122#64, u, g, heap, fs⟩
      (Onward p h b n ks name r m fs rest) := by
  have code := site.code.frozen now.later
  have code' := code .headerRehash
  have ⟨u4, u5, u3, u12, u9, u10, df, kept⟩ := regs
  obtain ⟨u6, chain⟩ := now.head
  rw [u6] at now
  have node := (site.nodes x (now.perm.subset (by simp))).frozen now.later
  have next : Owned (reads p) (writes p) 8 (x, 8) := node.next
  have ⟨tail, tailFixed⟩ := node.tail.user
  have value := node.code
  have divides := bucket_divides site.some site.few
  have place : Owned (reads p) (writes p) 8 _ :=
    site.place (i := bucketOf n (name x)) (Nat.mod_lt _ site.some)
  have link : readLE heap x 8 = rest.headD 0#64 := by
    cases rest with
    | nil => exact chain
    | cons y rest => exact chain.1
  have index := shift_three (bucketOf n (name x))
  have which : (hashCode (name x) % BitVec.ofNat 64 n) <<< 3 =
      BitVec.ofNat 64 (8 * bucketOf n (name x)) := by
    rw [bucket_umod site.some site.few, index]
  x_run code' 152 232
  rotate_left
  · rw [which]
    exact place.read
  rw [which, bucket_umod site.some site.few]
  refine leads_branch (fun empty => ?_) fun used => ?_
  · refine step_empty (done := done) site ?_ ?_ empty (by x_fact) (by x_fact) (by x_fact)
      (by x_fact)
    · simpa only [↓readPut] using now
    · constructor <;> x_fact
  · refine step_used (done := done) site ?_ ?_ used (by x_fact) (by x_fact) (by x_fact)
      (by x_fact)
    · simpa only [↓readPut] using now
    · constructor <;> x_fact

/-- The loop moves all nodes that are left. -/
theorem leads_headerMove (site : GrowSite p h b n ks name r m) (regs : MoveRegisters h b n r u)
    (now : Moving (user p) h b n ks name m done rest (u 6) (u 8) heap) :
    Leads p lib ⟨if rest = [] then coreAMD64HeaderRehashBase + 169#64
        else coreAMD64HeaderRehashBase + 122#64, u, g, heap, fs⟩
      (Reached (coreAMD64HeaderRehashBase + 169#64) fs fun v out => MoveRegisters h b n r v ∧
        ∃ ks', Moving (user p) h b n ks name m ks' [] (v 6) (v 8) out) := by
  induction rest generalizing done u g heap with
  | nil => exact reached ⟨regs, done, now⟩
  | cons x rest ih =>
    refine (step site regs now).bind fun ⟨pc, v, g, out, _⟩ ⟨at_, seg, regs, done', now'⟩ => ?_
    dsimp only at at_ seg
    rw [at_, seg]
    exact ih regs now'

end BtcLean.Impl.ISA.X86.Chain
