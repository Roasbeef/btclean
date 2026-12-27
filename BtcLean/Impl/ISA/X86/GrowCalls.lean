import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoFresh
import BtcLean.Impl.ISA.X86.KeyHashCalls

/-!
  # The runtime calls of bytes.growSlice on x86-64

  growSlice asks growslice for an array of bytes without old contents, clears
  the array and then runs a deferred function that asks for a panic. These calls
  belong to the Go runtime. This module states their contracts.

  Checked claims:
  * The routine keeps its frame, and it owns the new array.
  * After the call of memclrNoHeapPointers the routine still owns the array.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The largest array that growslice returns for a request of `n` bytes. The
allocator rounds up to a size class, or to a page for a large array. -/
def rounded (n : Nat) : Nat := 2 * n + 8192

/-- The library serves the append of `n` bytes to a nil slice, if there is room
for the largest new array. growslice does not clear the array, because the
caller overwrites the first `n` bytes. -/
def GrowsBytes (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdAMD64GrowSliceBase btcdAMD64GrowSlice I start s →
    s.regs 0 = 0 → s.regs 3 = word n → s.regs 1 = 0 → s.regs 7 = word n →
    s.regs 6 = btcdAMD64ByteTypeBase → 0 < n → n < 2 ^ 62 →
    Constant p I s.mem (btcdAMD64ByteTypeBase, btcdAMD64ByteType) →
    (∀ k ≤ rounded n, H.charge k ≤ H.room s.mem) →
    Answers lib s fun t => Back s t ∧ t.regs 3 = word n ∧ ∃ cap, t.regs 1 = word cap ∧ n ≤ cap ∧
      cap ≤ rounded n ∧ New p H (t.regs 0) cap s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge cap) s.mem t.mem

/-- The library clears every range that may be written. The range does not hold
the return address. -/
def Clears (p : Permissions) (lib : Library) (H : GoHeap) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H 0 8 btcdAMD64MemClearBase btcdAMD64MemClear I start s →
    Span p.writable (s.regs 0) (s.regs 3).toNat →
    Span (StackArea.mk (s.regs 4) 0 8).Off (s.regs 0) (s.regs 3).toNat →
    Answers lib s fun t => Back s t ∧ Changes [(s.regs 0, (s.regs 3).toNat)] s.mem t.mem

/-- A deferred function asks gorecover for the current panic. The verified runs
have no panic, so the reply is nil. -/
def Recovers (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 8 btcdAMD64GoRecoverBase btcdAMD64GoRecover I start s →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      GoEffect p writerAssert H (s.regs 4) [] 0 s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret o : Word}
  {depth d cost n size : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {post : State → Prop}

/-- A routine asks for a new array of bytes. -/
theorem Kept.grow_bytes (grows : GrowsBytes p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GrowSliceBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (btcdAMD64ByteTypeBase, btcdAMD64ByteType)) (at0 : u.regs 0 = 0)
    (args : u.regs 3 = word n ∧ u.regs 1 = 0 ∧ u.regs 7 = word n)
    (type : u.regs 6 = btcdAMD64ByteTypeBase) (some : 0 < n) (small : n < 2 ^ 62)
    (room : ∀ k ≤ rounded n, cost + H.charge k ≤ H.room first)
    (avoid : Avoid l [(0, 40)] L.top) (fits : 40 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge cap) t.mem →
      t.regs 3 = word n → t.regs 1 = word cap → n ≤ cap → cap ≤ rounded n →
      New p H (t.regs 0) cap m t.mem → Served p lib post t) : Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have slots : 48 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  refine (grows n I start u (at_.enter h.frame text deep slots canonical) at0 args.1 args.2.1
    args.2.2 type some small (KeyHash.desc_at h at_ some' desc) fun k le => by
      have := room k le
      have := h.effect.grown.room
      have := hidden.grown.room
      omega).run fun t ⟨back, t3, cap, t1, le, most, new, effect⟩ => ?_
  exact next t cap (at_.back back) (h.called at_ some' effect avoid fits) t3 t1 le most
    (new.before hidden.grown)

/-- A routine clears a part of an object that was free at the start. -/
theorem Kept.clears (clears : Clears p lib H)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64MemClearBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MemClearBase, btcdAMD64MemClear)) (deep : 8 ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (at0 : u.regs 0 = o)
    (count : (u.regs 3).toNat ≤ size)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l cost t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I o size t.mem → Served p lib post t) :
    Served p lib post u := by
  have hidden := at_.hidden h.frame deep
  have own' := at_.owned h.frame (d := 0) (slots := 8) deep (by omega) own
  have part {q : Word → Prop} (all : Span q o size) : Span q (u.regs 0) (u.regs 3).toNat := by
    rw [at0]
    exact ⟨by have := all.1; omega, fun i hi => all.2 i (by omega)⟩
  refine (clears I start u (at_.enter h.frame text deep (by omega) canonical) (part own.write)
    (part own'.off)).run fun t ⟨back, writes⟩ => ?_
  have writes : Changes [(o, size)] u.mem t.mem := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    have := off _ (.head _)
    dsimp only at this ⊢
    rw [at0]
    omega
  have mid := h.entered at_ deep
  have owned := own.after hidden.grown
  exact next t (at_.back back) (mid.object owned free writes)
    (owned.after (owned.own (C := writerAssert) (List.mem_singleton_self _) writes).grown)

/-- A routine asks for the current panic. -/
theorem Kept.recovers (recovers : Recovers p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GoRecoverBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GoRecoverBase, btcdAMD64GoRecover)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l cost t.mem →
      t.regs 0 = 0 → Served p lib post t) : Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  refine (recovers I start u (at_.enter h.frame text deep (by omega) canonical)).run
    fun t ⟨back, zero, effect⟩ => ?_
  have e := at_.effect (qs := []) h.frame some' effect fun r mem => nomatch mem
  exact next t (at_.back back) (by
    simpa using h.step (rs := []) e (fun q mem => ⟨h.inside q mem, nofun⟩) nofun) zero

end BtcLean.Impl.ISA.X86
