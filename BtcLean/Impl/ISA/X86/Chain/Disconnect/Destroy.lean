import BtcLean.Impl.ISA.X86.Chain.Disconnect.FreeRows
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Locals

/-!
# The end of `DisconnectBlock`

The function destroys its undo data and returns.

Checked claims:

* `Walk.freed`: the destructor keeps the view.
* `leads_destroy`: the function returns its answer, and the view is as before.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Unused Since Through copy_head copy_slice fixed_copy
  taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v block index b : Word} {r : Nat → Word} {F₀ F pre : List (Word × Nat)} {c cap : Nat}
  {rows : List UndoRow} {coins : UtxoSet} {m₀ m₁ m out : Memory} {post : State → Prop}

/-- The destructor keeps the view. The blocks that it returns were not in use at the call. -/
theorem Walk.freed (walk : Walk V r v F₀ m₀ c F coins m) (ground : Ground p H r F₀ m₀)
    (freed : Freed H [calleeStack r] F pre m out) (new : ∀ x ∈ pre, Unused H m₀ x) :
    Walk V r v F₀ m₀ c F coins out := by
  obtain ⟨⟨gone, since, inside⟩, same⟩ := freed
  have small : Part (calleeStack r) (r 4 - 66072#64, 66080) := by unfold calleeStack; region
  have part : Part (calleeStack r) (disconnectStack r) := by
    unfold calleeStack disconnectStack
    region
  have off : ∀ q ∈ gone ++ [calleeStack r], ∀ f ∈ F, Apart q f := fun q mem f here => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ((inside q mem).2.2 f here).symm
    · obtain rfl := List.mem_singleton.mp mem
      exact ((walk.off ground f here).mono_right small).symm
  have pos : ∀ g ∈ gone, 0 < g.2 := fun g mem => (inside g mem).2.1
  have fresh : ∀ x, H.taken m₀ x → Outside gone x := fun x own =>
    outside_iff.mpr fun g mem hit => new g (inside g mem).1 x hit own
  refine ⟨⟨fun x own gap => ?_, fun x own gap => ?_, fun a k some nonzero live gap => ?_,
    fun k all => ?_⟩, walk.spread, V.after walk.view since same pos off, walk.same.trans same⟩
  · have first := walk.through.keeps x own gap
    have second := since.keeps x first.2 (outside_iff.mpr fun q mem hit => by
      rcases List.mem_append.mp mem with mem | mem
      · exact outside_iff.mp (fresh x own) q mem hit
      · obtain rfl := List.mem_singleton.mp mem
        exact outside_iff.mp gap _ (List.mem_append_right _ (.head _)) (part x hit))
    exact ⟨second.1.trans first.1, second.2⟩
  · exact since.used x (walk.through.used x own gap) (fresh x own)
  · refine since.blocks a k some nonzero (walk.through.blocks a k some nonzero live gap)
      fun g mem eq => ?_
    have own : H.taken m₀ a := by
      have := Heap.block_owned live 0 some
      rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
    refine new g (inside g mem).1 a ?_ own
    rw [Hits, eq, BitVec.sub_self]
    exact pos g mem
  · exact V.room_after walk.view since same pos off k (walk.through.room k all)

/-- The frame is as before. -/
private theorem frame_copy (ground : Ground p H r F₀ m₀)
    (walk : Walk V r v F₀ m₀ c F coins m) (freed : Freed H [calleeStack r] F pre m out)
    (new : ∀ x ∈ pre, Unused H m₀ x) : Copy m out (r 4 - 456#64) (r 4 - 456#64) 464 := by
  have part : Part (r 4 - 456#64, 464) (r 4 - 66072#64, 66080) := by region
  refine freed.copy (taken_part (walk.taken ground) part) (fun x mem =>
    (Unused.apart (new x mem) ground.taken).mono_right part) fun q mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  unfold calleeStack
  region

set_option maxRecDepth 65536 in
/-- The function deletes the vector of its undo data and returns. -/
private theorem leads_leave (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m₀) (ground : Ground p H r F₀ m₀)
    (walk : Walk V r v F₀ m₀ c F coins m) (locals : Locals r fs block index v m₀ m)
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (new : ∀ g ∈ undoDataRanges b cap rows, Unused H m₀ g)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F (fun k _ => k < 0) m)
    (order : destroyOrder b cap rows = pre ++ [(b, 24 * cap)])
    {u : Nat → Word} {f : Flags} {heap : Memory} (freed : Freed H [calleeStack r] F pre m heap)
    (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = b) (df : Forward u)
    (done : ∀ q g out, Walk V r v F₀ m₀ c F coins out → (∀ x ∈ F, Copy m out x.1 x.1 x.2) →
      q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      q 0 = BitVec.setWidth 64 (BitVec.setWidth 32 (u 3)) →
      Leads p lib ⟨readLE m₀ (r 4) 8, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1181#64, u, f, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have link := ground.link
  have top := ground.top
  have stack := ground.stack
  unfold disconnectStack at stack
  have fresh : ∀ x ∈ destroyOrder b cap rows, Unused H m₀ x := fun x mem =>
    new x ((destroyOrder_perm b cap rows).mem_iff.mp mem)
  have early : ∀ x ∈ pre, Unused H m₀ x := fun x mem => fresh x (by
    rw [order]
    exact List.mem_append_left _ mem)
  have gaps := was.gaps.perm (destroyOrder_perm b cap rows).symm fun h => h.symm
  rw [order] at gaps
  have now := (walk.freed ground freed early).taken ground
  have limit : readLE heap (r 4 - 376#64) 8 = b + BitVec.ofNat 64 (24 * cap) := by
    have := undo.head.2.2
    rw [show r 4 - 392#64 + 16#64 = r 4 - 376#64 by bv_omega] at this
    rw [← this]
    exact read_copied (by
      have := copy_slice (frame_copy ground walk freed early) (o := 80) (k := 8) (by omega)
      rwa [show r 4 - 456#64 + BitVec.ofNat 64 80 = r 4 - 376#64 by bv_omega] at this)
  have nonzero := was.nonzero
  have some := was.some
  have wrap := was.wrap
  have code' := ((code.frozen walk.same).frozen freed.same) .disconnectBlock
  x_run code'
  rw [ite_eq_right nonzero]
  x_run code'
  have changes : Changes [(r 4 - 464#64, 8)] heap (Btcd.RiscV.storeLE 8 heap
      (r 4 + 18446744073709551152#64) 4159412#64) := by region
  have back : readLE (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551152#64) 4159412#64)
      (r 4 + 18446744073709551152#64) 8 = 4159412#64 := by x_fact
  refine leads_deleteVector (n := 24 * cap) host cover ground now freed changes ?_ df ?_
    (freed.block (by omega) nonzero undo.live
      fun x hit => (List.pairwise_append.mp gaps).2.2 x hit _ (.head _)) (by omega) ?_ (by omega)
    (undo.off _ (.head _)) ?_
  · simp only [↓readPut]
    bv_omega
  · simp only [↓readPut]
    rw [back, canonical_literal (by decide)]
    trivial
  · simp only [↓readPut]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · intro q g' out q4 kept qdf freed'
    simp only [↓readPut] at freed' ⊢
    rw [back]
    rw [← order] at freed'
    have last := walk.freed ground freed' fresh
    have copy := frame_copy ground walk freed' fresh
    have ⟨_, _, _, _, canary, ⟨s3, s12, s13, s14, s15, s5⟩, ret⟩ :=
      locals.copied (copy_head copy (by omega)) (by
        have := copy_slice copy (o := 392) (k := 72) (by omega)
        rwa [show r 4 - 456#64 + BitVec.ofNat 64 392 = r 4 - 64#64 by bv_omega] at this)
    have q3 : q 3 = u 3 := kept 3 (by decide)
    have q5 : q 5 = r 4 - 8#64 := (kept 5 (by decide)).trans u5
    have fixedGuard : readLE out (fs + 40#64) 8 = readLE m₀ (fs + 40#64) 8 :=
      read_copied (fixed_copy (p := user p) last.same guardFixed)
    clear copy
    have linkNow : Canonical (readLE out (r 4) 8) := ret ▸ link
    have code'' := (code.frozen last.same) .disconnectBlock
    x_run code''
    x_run code''
    refine done _ _ out last (fun x mem => ?_) rfl (by x_fact) qdf rfl
    have small : Part (calleeStack r) (r 4 - 66072#64, 66080) := by unfold calleeStack; region
    exact freed'.kept mem (V.taken walk.view x mem) fun q hit => by
      obtain rfl := List.mem_singleton.mp hit
      exact ((walk.off ground x mem).mono_right small).symm

set_option maxRecDepth 65536 in
/-- From the start of the destructor on, the function returns the answer `a` in EBX. -/
theorem leads_destroy (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m₀) (ground : Ground p H r F₀ m₀)
    (walk : Walk V r v F₀ m₀ c F coins m) (locals : Locals r fs block index v m₀ m)
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (new : ∀ g ∈ undoDataRanges b cap rows, Unused H m₀ g)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F (fun k _ => k < 0) m)
    {u : Nat → Word} {f : Flags} (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64)
    (df : Forward u) {a : BitVec 32} (u3 : u 3 = a.setWidth 64)
    (done : ∀ q g out, Walk V r v F₀ m₀ c F coins out → (∀ x ∈ F, Copy m out x.1 x.1 x.2) →
      q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      q 0 = a.setWidth 64 → Leads p lib ⟨readLE m₀ (r 4) 8, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1065#64, u, f, m, fs⟩ post := by
  have stack := ground.stack
  unfold disconnectStack at stack
  obtain ⟨head, last, -⟩ := undo.head
  rw [show r 4 - 392#64 + 8#64 = r 4 - 384#64 by bv_omega] at last
  have order : destroyOrder b cap rows = firstRows rows rows.length ++ [(b, 24 * cap)] := by
    unfold destroyOrder firstRows
    rw [List.take_length]
  have fresh : ∀ x ∈ destroyOrder b cap rows, Unused H m₀ x := fun x mem =>
    new x ((destroyOrder_perm b cap rows).mem_iff.mp mem)
  have taken := walk.taken ground
  have wrap := was.wrap
  have fit := was.fit
  have code' := (code.frozen walk.same) .disconnectBlock
  x_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have none : rows.length = 0 := by
      have := same_offset (b := b) (w := 24) (i := 0) (n := rows.length) (by decide) (by omega)
        (by omega) ((BitVec.add_zero _).trans yes.symm)
      exact this.symm
    refine leads_leave host cover code ground walk locals was new undo order ?_ u4 u5 rfl df
      fun q g out walk' view q4 kept qdf q0 => done q g out walk' view q4 kept qdf ?_
    · have empty : firstRows rows rows.length = [] := by rw [none]; rfl
      rw [empty]
      exact .start
    · refine q0.trans ?_
      simp only [↓readPut, narrow_wide]
  · have some : 0 < rows.length := Nat.pos_of_ne_zero fun zero => no (by
      rw [zero]
      exact BitVec.add_zero _)
    x_run code' 1088
    refine leads_freeRows (F := F) (n := rows.length) (k := 0) host cover (code.frozen walk.same)
      ground taken (fun x mem => Unused.apart (fresh x mem) ground.taken) was undo
      (Nat.zero_add _) some .start (BitVec.add_zero _).symm rfl u4 df
      fun q g heap freed q4 kept qdf => ?_
    have early : ∀ x ∈ firstRows rows rows.length, Unused H m₀ x := fun x mem => fresh x (by
      rw [order]
      exact List.mem_append_left _ mem)
    have headNow : readLE heap (r 4 - 392#64) 8 = b := by
      rw [← head]
      exact read_copied (by
        have := copy_slice (frame_copy ground walk freed early) (o := 64) (k := 8) (by omega)
        rwa [show r 4 - 456#64 + BitVec.ofNat 64 64 = r 4 - 392#64 by bv_omega] at this)
    have q5 : q 5 = r 4 - 8#64 := (kept 5 (by decide)).trans u5
    have q15 : q 15 = a.setWidth 64 := kept 15 (by decide)
    have code'' := ((code.frozen walk.same).frozen freed.same) .disconnectBlock
    clear head
    x_run code'' 1181
    refine leads_leave host cover code ground walk locals was new undo order freed q4 q5 rfl qdf
      fun q' g out walk' view q4 kept qdf q0 => done q' g out walk' view q4 kept qdf (q0.trans ?_)
    simp only [↓readPut, narrow_wide]

end BtcLean.Impl.ISA.X86.Chain
