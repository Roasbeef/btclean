import BtcLean.Impl.ISA.X86.Chain.Disconnect.Freed
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Ground
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Stores
import BtcLean.Impl.ISA.X86.Chain.MallocCalls

/-!
# The calls of the destructor of the undo data

`DisconnectBlock` returns the script of a coin with `free` and the block of a vector with
`operator delete`.

Checked claims:

* `leads_freeScript`, `leads_deleteVector`: each call returns the block, and the rest of the undo
  data and the frame stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs pc : Word}
  {r u : Nat → Word} {f : Flags} {F₀ F pre : List (Word × Nat)} {n : Nat}
  {m₀ m heap mid : Memory} {post : State → Prop}

/-- A call that returns the block in RDI. -/
private theorem leads_give (host : Host p lib fs) (ground : Ground p H r F₀ m₀)
    (taken : H.Owned heap (r 4 - 66072#64) 66080) (freed : Freed H [calleeStack r] F pre m heap)
    (changes : Changes [(r 4 - 464#64, 8)] heap mid) (u4 : u 4 = r 4 - 464#64)
    (live : H.block heap (u 7) n) (pos : 0 < n) (off : ∀ f ∈ F, Apart f (u 7, n))
    (call : Owned (reads p) (writes p) 16 (u 4 - 4104#64, 4104) → Shown (reads p) 8 (u 4, 8) →
      H.block mid (u 7) n → Leads p lib ⟨pc, u, f, mid, fs⟩ (Handed H ⟨pc, u, f, mid, fs⟩
        [(u 7, n), (u 4 - 4096#64, 4096)]
        fun _ out => H.Release [(u 4 - 4096#64, 4096)] mid out (u 7) n))
    (next : ∀ q g out, q 4 = r 4 - 456#64 → Keeps saved q u → Forward q →
      Freed H [calleeStack r] F (pre ++ [(u 7, n)]) m out →
      Leads p lib ⟨readLE mid (u 4) 8, q, g, out, fs⟩ post) :
    Leads p lib ⟨pc, u, f, mid, fs⟩ post := by
  have stack := ground.stack
  unfold disconnectStack at stack
  have link : H.Owned heap (r 4 - 464#64) 8 := taken_part taken (by region)
  have own : ∀ q ∈ [(r 4 - 464#64, 8)], H.Owned heap q.1 q.2 := by simpa using link
  have frozen : Frozen (user p) heap mid := fun x fixed => changes x (outside_iff.mpr
    fun q mem hit => by
      have cell : Owned (reads p) (writes p) 8 (r 4 - 464#64, 8) := by region
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨i, lt, eq⟩ := hit.offset
      exact fixed (eq ▸ cell.write.2 i lt))
  have stored := freed.stores changes own (by
    simp only [List.mem_singleton, exists_eq_left, calleeStack, forall_eq]
    region) frozen
  refine leads_handed (call (by rw [u4]; region) (by rw [u4]; region)
    ((Heap.same changes own).2.1 ▸ live)) host.keep
    fun q g out top kept df _ release same => next q g out ?_ kept df ?_
  · rw [top, u4]
    bv_omega
  · refine stored.release release ?_ pos off same
    simp only [List.mem_singleton, exists_eq_left, calleeStack, u4, forall_eq]
    region

/-- `free` returns the script of a coin. -/
theorem leads_freeScript (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (ground : Ground p H r F₀ m₀) (taken : H.Owned heap (r 4 - 66072#64) 66080)
    (freed : Freed H [calleeStack r] F pre m heap)
    (changes : Changes [(r 4 - 464#64, 8)] heap mid) (u4 : u 4 = r 4 - 464#64) (df : Forward u)
    (link : Canonical (readLE mid (u 4) 8)) (live : H.block heap (u 7) n) (pos : 0 < n)
    (off : ∀ f ∈ F, Apart f (u 7, n))
    (next : ∀ q g out, q 4 = r 4 - 456#64 → Keeps saved q u → Forward q →
      Freed H [calleeStack r] F (pre ++ [(u 7, n)]) m out →
      Leads p lib ⟨readLE mid (u 4) 8, q, g, out, fs⟩ post) :
    Leads p lib ⟨367856#64, u, f, mid, fs⟩ post :=
  leads_give host ground taken freed changes u4 live pos off
    (fun stack top block => leads_free cover link df stack top block) next

/-- `operator delete` returns the block of a vector. -/
theorem leads_deleteVector (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (ground : Ground p H r F₀ m₀) (taken : H.Owned heap (r 4 - 66072#64) 66080)
    (freed : Freed H [calleeStack r] F pre m heap)
    (changes : Changes [(r 4 - 464#64, 8)] heap mid) (u4 : u 4 = r 4 - 464#64) (df : Forward u)
    (link : Canonical (readLE mid (u 4) 8)) (live : H.block heap (u 7) n) (pos : 0 < n)
    (size : u 6 = BitVec.ofNat 64 n) (small : n < 2 ^ 64) (off : ∀ f ∈ F, Apart f (u 7, n))
    (next : ∀ q g out, q 4 = r 4 - 456#64 → Keeps saved q u → Forward q →
      Freed H [calleeStack r] F (pre ++ [(u 7, n)]) m out →
      Leads p lib ⟨readLE mid (u 4) 8, q, g, out, fs⟩ post) :
    Leads p lib ⟨11524928#64, u, f, mid, fs⟩ post :=
  leads_give host ground taken freed changes u4 live pos off
    (fun stack top block => leads_delete cover link df stack top size small block) next

end BtcLean.Impl.ISA.X86.Chain
