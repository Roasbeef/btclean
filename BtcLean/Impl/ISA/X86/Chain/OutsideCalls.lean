import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.HeapLibrary

/-!
  # Storage calls of Core's block validation on x86-64

  Strings and vectors live in blocks of the allocator. A call of the allocator
  may also change free bytes, which no list of ranges can name. The caller
  learns that the bytes in use outside the listed ranges keep their values.

  Checked claims:
  * `leads_new`: `operator new` returns a new block.
  * `leads_delete`: `operator delete` takes a block back.
  * `leads_handed`: the caller continues after such a call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The bytes that the program may use, in the terms of the RV64 proofs. -/
abbrev UserData (p : Permissions) : Word → Prop := RV64.CoreSpend.Data (user p)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {fs : Word} {n : Nat} {pc x : Word} {rs : List (Word × Nat)}
  {out : (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- The allocator in the terms of the contract. The predicates of the RV64 proofs
speak of the same allocator and of the restricted permissions. -/
def native (H : Heap (UserData p)) : Heap (Data p) :=
  { H with
    usable := fun m x free =>
      have ⟨one, two⟩ := H.usable m x free
      ⟨one.1, one.2, two.2⟩
    lent := fun m a n live i lt =>
      have ⟨one, two⟩ := H.lent m a n live i lt
      ⟨one.1, one.2, two.2⟩ }

/-- The function entered in `s` has returned. Bytes in use outside the ranges
`rs` keep their values, and `out` holds of the registers and the memory. -/
structure Handed (H : Heap (UserData p)) (s : State) (rs : List (Word × Nat))
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop extends CoreSha.Back s t where
  /-- The memory that may differ. -/
  keeps : H.Keeps rs s.mem t.mem
  /-- The result. -/
  out : out t.regs t.mem

/-- A called function and the rest of its caller. -/
theorem leads_handed (h : Leads p lib ⟨pc, r, f, m, fs⟩ (Handed H ⟨pc, r, f, m, fs⟩ rs out))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps saved q r → Forward q → H.Keeps rs m heap →
      out q heap → Frozen (user p) m heap →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨⟨at_, top, kept, tls, df⟩, changes, out⟩, same⟩ := both
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_
  subst tls
  exact k q g heap top kept df changes out same

/-- Call a function that may use the allocator. The names are those of the new
registers and the new memory, then of the fact that only writable bytes
changed, of the kept bytes and of the result. -/
syntax "x_heap " term " with " ident ident ident ident rcasesPat : tactic

macro_rules
  | `(tactic| x_heap $spec with $q $heap $same $keeps $out) => `(tactic|
    (refine leads_handed (by apply $spec <;> x_side) (by assumption) ?_
     intro $q flags $heap top kept forward $keeps out frozen
     have $same := frozen
     try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero]
       at top $keeps:ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     revert out
     rintro $out:rcasesPat))

/-- The state behind a return instruction with the caller's registers. -/
theorem handed_back (at_ : x = readLE m (r 4) 8) (top : u 4 = r 4 + 8#64) (kept : Keeps saved u r)
    (df : Forward u) (keeps : H.Keeps rs m heap) (ok : out u heap) :
    Leads p lib ⟨x, u, g, heap, fs⟩ (Handed H ⟨pc, r, f, m, fs⟩ rs out) :=
  .done ⟨⟨at_, top, kept, rfl, df⟩, keeps, ok⟩

/-- A function that jumps to another function returns when that one does. -/
theorem handed_tail {q : Nat → Word} {pc' : Word} {qs : List (Word × Nat)}
    {out' : (Nat → Word) → Memory → Prop}
    (h : Leads p lib ⟨pc', q, g, heap, fs⟩ (Handed H ⟨pc', q, g, heap, fs⟩ qs out'))
    (link : readLE heap (q 4) 8 = readLE m (r 4) 8) (top : q 4 = r 4) (kept : Keeps saved q r)
    (ok : ∀ regs last, H.Keeps qs heap last → out' regs last →
      H.Keeps rs m last ∧ out regs last) :
    Leads p lib ⟨pc', q, g, heap, fs⟩ (Handed H ⟨pc, r, f, m, fs⟩ rs out) :=
  h.mono fun _ ⟨back, keeps, done⟩ => ⟨⟨back.pc.trans link, back.top.trans
    (congrArg (· + 8#64) top), fun j mem => (back.kept j mem).trans (kept j mem), back.tls,
    back.direction⟩, (ok _ _ keeps done).1, (ok _ _ keeps done).2⟩

/-- Replace the memory by a variable of which only the listed facts are known. -/
theorem leads_pause {known : Memory → Prop} (now : known m)
    (k : ∀ heap, known heap → Leads p lib ⟨pc, r, f, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := k m now

private theorem entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 4096 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- A call of `operator new`. -/
theorem leads_new (cover : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (size : r 7 = BitVec.ofNat 64 n) (some : 0 < n)
    (small : n ≤ largeLimit) (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨11531968#64, r, f, m, fs⟩ (Handed H ⟨11531968#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q heap => H.Grant [(r 4 - 4096#64, 4096)] m heap n (q 0)) := by
  have count : (r 7).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨11531968#64, r, f, m, fs⟩
    ⟨.new, rfl, entry link df stack top _, by
      change 0 < (r 7).toNat ∧ (r 7).toNat ≤ largeLimit ∧ ∃ k, H.room m (k + units (r 7).toNat)
      rw [count]
      exact ⟨some, small, room⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant : (native H).Grant [(r 4 - 4096#64, 4096)] m t.mem (r 7).toNat (t.regs 0) :=
    effect .new rfl
  rw [count] at grant
  obtain ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩ := grant
  have grant : H.Grant [(r 4 - 4096#64, 4096)] m t.mem n (t.regs 0) :=
    ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩
  exact ⟨back, grant.keeps, grant⟩

/-- A call of `operator delete` with the size of the block. -/
theorem leads_delete (cover : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (size : r 6 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (block : H.block m (r 7) n) :
    Leads p lib ⟨11524928#64, r, f, m, fs⟩ (Handed H ⟨11524928#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)]
      fun _ heap => H.Release [(r 4 - 4096#64, 4096)] m heap (r 7) n) := by
  have count : (r 6).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨11524928#64, r, f, m, fs⟩
    ⟨.delete, rfl, entry link df stack top _, by
      change H.block m (r 7) (r 6).toNat
      rwa [count]⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have release : (native H).Release [(r 4 - 4096#64, 4096)] m t.mem (r 7) (r 6).toNat :=
    effect .delete rfl
  rw [count] at release
  have release : H.Release [(r 4 - 4096#64, 4096)] m t.mem (r 7) n :=
    ⟨release.kept, release.taken, release.blocks, release.room⟩
  exact ⟨back, release.keeps, release⟩

end BtcLean.Impl.ISA.X86.Chain
