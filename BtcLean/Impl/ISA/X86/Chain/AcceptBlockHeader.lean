import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Body

/-!
  # `AcceptBlockHeader` of Core on x86-64

  `ChainstateManager::AcceptBlockHeader` decides if a header joins the tree of all headers.

  Checked claims:
  * `leads_acceptBlockHeader`: the function returns true only for a header that the index has
    already, or for a new header that passes all checks. In the second case the index has the
    header afterwards. If the function returns false, there is a reason for the code in the
    state. The index is correct in every case.
  * `HeaderOutcome.rule`: a new header that the function accepts satisfies the header rule of the
    specification on top of the branch of its previous header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeaderIndex HeaderIndexAt RejectedState Since link_part oldArray
  tableParts)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (NewHeader Refusal markParts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open AcceptHeader
open Wide

/-- The result `v` of the function. The registers were `r` and the memory was `m` at the start.
The index was `I`. The function gives the entry of an accepted header to the caller. -/
def HeaderOutcome (p : Permissions) (H : Heap (UserData p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (c : Word) (shows : Nat → Prop)
    (r : Nat → Word) (m : Memory) (v : Word) (out : Memory) : Prop :=
  (v = 1#64 ∧ (∃ y ∈ I.nodes, I.name y = x.hash ∧
      (x.hash = genesis ∨ readLE m (y + 128#64) 4 &&& 96#64 = 0#64) ∧
      (r 1 ≠ 0#64 → readLE out (r 1) 8 = y + 40#64)) ∧
      Since H [] (ownParts r) (acceptCost I) m out ∧ HeaderIndexAt (user p) H c I out) ∨
    (v = 1#64 ∧ enoughWork r ≠ 0#64 ∧ ∃ y, NewHeader P I x shows m y ∧ ∃ J z gone,
      Added p H c I J x y z gone (ownParts r ++ growParts I c) (acceptCost I) r m out) ∨
    (v = 0#64 ∧ ∃ code, Refusal P I x shows (enoughWork r) m code ∧
      (code = 3#64 ∨ code = 10#64 ∨ ¬I.Has x.hash) ∧ RejectedState (user p) H (r 2) code m out ∧
        Since H [] (ownParts r ++ markParts I c) (acceptCost I) m out ∧
          ∃ t key, HeaderIndexAt (user p) H c (I.withChanged t key) out)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log v : Word}
  {r : Nat → Word} {m out : Memory} {shows : Nat → Prop} {f : Flags}

/-- A new header that the function accepts satisfies the header rule. -/
theorem HeaderOutcome.rule (h : HeaderOutcome p H P genesis I x c shows r m v out)
    (yes : v = 1#64) (new : ¬I.Has x.hash) :
    ∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧
      P.headerRule.Holds ((I.branch y).headers, x) ∧
        ∃ now, shows now ∧ futureTimeRule.Holds (now, x) := by
  rcases h with ⟨_, ⟨y, mem, named, _⟩, _⟩ | ⟨_, _, y, passed, _⟩ | ⟨no, _⟩
  · exact absurd (List.mem_map.mpr ⟨y, mem, named⟩) new
  · exact ⟨y, passed.mem, passed.named, passed.headerRule, passed.time⟩
  · exact absurd (yes.symm.trans no) (by decide)

/-- The memory that the function changes belongs to the caller's places or to the index. -/
private theorem in_parts {s : Word × Nat} (mem : s ∈ ownParts r) :
    ∃ q ∈ ownParts r ++ I.parts c, Part s q := ⟨s, List.mem_append_left _ mem, .refl⟩

/-- The changed entries belong to the index. -/
private theorem marks_in (index : HeaderIndexAt (user p) H c I m) :
    ∀ s ∈ ownParts r ++ markParts I c, ∃ q ∈ ownParts r ++ I.parts c, Part s q := by
  intro s mem
  rcases List.mem_append.mp mem with mem | mem
  · exact in_parts mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      have shown := (index.table.nodes y inside).shown
      exact ⟨(y, 200), List.mem_append_right _ (I.table_part (by simp [tableParts, inside])),
        by region⟩
    · exact ⟨s, List.mem_append_right _ (I.changed_part mem), .refl⟩

/-- The changes for a new entry belong to the index. -/
private theorem added_in {gone : List (Word × Nat)}
    (old : gone = [] ∨ gone = oldArray (c + 2528#64) I.array I.buckets) :
    ∀ s ∈ gone ++ (ownParts r ++ growParts I c), ∃ q ∈ ownParts r ++ I.parts c, Part s q := by
  have table {q : Word × Nat} (part : q ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes) :
      q ∈ ownParts r ++ I.parts c := List.mem_append_right _ (I.table_part part)
  intro s mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases old with rfl | rfl
    · exact absurd mem List.not_mem_nil
    · rw [oldArray] at mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rw [List.mem_singleton.mp mem]
        exact ⟨_, table (by simp [tableParts]), .refl⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact in_parts mem
  simp only [growParts, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | mem | mem
  · exact ⟨_, List.mem_append_right _ (.head _), .refl⟩
  · obtain ⟨q, inside, part⟩ := link_part mem
    exact ⟨q, table inside, part⟩
  · exact ⟨s, List.mem_append_right _ (I.changed_part mem), .refl⟩

/-- The function decides if the header `x` joins the index `I`. -/
theorem leads_acceptBlockHeader
    (site : Site p (user p) lib H P genesis I x fs a c (acceptCost I) r m)
    (cover : Cover p lib H shows log c) (more : I.nodes.length + 1 < 2 ^ 22) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64AcceptBlockHeaderBase, r, f, m, fs⟩ (ownParts r ++ I.parts c) fun q out =>
        Frozen (user p) m out ∧ HeaderOutcome p H P genesis I x c shows r m (q 0) out) := by
  refine from_there (accept_body site cover more) ?_
  rintro v g out (⟨y, mem, named, clean, yes, rest, frame, same, since, given⟩ |
    ⟨yes, rest, frame, enough, y, passed, J, z, gone, added⟩ |
    ⟨code, reason, new, ⟨no, rest, frame, same, since, rejected⟩, index⟩)
  · refine leave site frame rest yes fun q g q0 q4 kept df => ?_
    exact handed_back rfl q4 kept df (since.keeps.parts fun s mem => in_parts mem)
      ⟨same, .inl ⟨q0, ⟨y, mem, named, clean, given⟩, since,
        site.index.since since same (fun zero => site.host.null zero.2) site.ownGap⟩⟩
  · refine leave site frame rest yes fun q g q0 q4 kept df => ?_
    exact handed_back rfl q4 kept df (added.since.keeps.parts (added_in added.old))
      ⟨added.same, .inr (.inl ⟨q0, enough, y, passed, J, z, gone, added⟩)⟩
  · refine leave site frame rest no fun q g q0 q4 kept df => ?_
    exact handed_back rfl q4 kept df (since.keeps.parts (marks_in site.index))
      ⟨same, .inr (.inr ⟨q0, code, reason, new, rejected, since, index⟩)⟩

end BtcLean.Impl.ISA.X86.Chain
