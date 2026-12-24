import BtcLean.Impl.ISA.GoHeap

/-!
  # The type assertion of a hash to a writer

  DoubleHashRaw and the BIP341 signature hash assert that their digest
  implements io.Writer. The compiled code first probes a small cache that
  belongs to the runtime. Each of the two sites has its own cache. The runtime
  replaces that cache now and then, so its contents are not fixed. This module
  states what a valid cache is. Both 64-bit targets use the same layout.

  Checked claims:
  * A valid cache and a valid method table depend only on the runtime's
    records.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)

/-- The linked addresses and constants of one assertion, which can occur at
several sites. -/
structure GoAssert where
  /-- The words that point to the caches, one for each site. -/
  cells : List Word
  /-- The descriptor of the concrete digest pointer type. -/
  type : Word
  /-- The hash of that type. -/
  hash : Word
  /-- The entry of the digest's Write method. -/
  write : Word

namespace GoAssert

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {m heap : Memory} {a tab b k t : Word}
  {n : Nat}

/-- A readable range that belongs to the runtime. -/
def Kept (p : Permissions) (H : GoHeap) (a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ Span p.readable a n ∧ Span H.records a n

/-- A method table of the digest as a writer. -/
def Table (C : GoAssert) (p : Permissions) (H : GoHeap) (m : Memory) (tab : Word) : Prop :=
  Kept p H tab 32 ∧ readLE m (tab + 24) 8 = C.write

/-- The cache entry that a probe with this counter reads. -/
def slot (b k t : Word) : Word := ((t &&& k) <<< 4) + 8 + b

/-- A probe ends after `n` further entries, at a free entry or at the entry of
the digest type. -/
def Probe (C : GoAssert) (p : Permissions) (H : GoHeap) (m : Memory) (b k : Word) :
    Nat → Word → Prop
  | 0, t => Kept p H (slot b k t) 16 ∧ (readLE m (slot b k t) 8 = 0 ∨
      readLE m (slot b k t) 8 = C.type ∧ C.Table p H m (readLE m (slot b k t + 8) 8))
  | n + 1, t => Kept p H (slot b k t) 16 ∧ readLE m (slot b k t) 8 ≠ 0 ∧
      readLE m (slot b k t) 8 ≠ C.type ∧ Probe C p H m b k n (t + 1)

/-- The cache of one site is valid if every probe for the digest type ends. -/
def CachedAt (C : GoAssert) (p : Permissions) (H : GoHeap) (m : Memory) (cell : Word) : Prop :=
  Kept p H cell 8 ∧ Kept p H (readLE m cell 8) 8 ∧
    ∃ n, C.Probe p H m (readLE m cell 8) (readLE m (readLE m cell 8) 8) n C.hash

/-- The caches of all sites are valid. -/
def Cached (C : GoAssert) (p : Permissions) (H : GoHeap) (m : Memory) : Prop :=
  ∀ cell ∈ C.cells, C.CachedAt p H m cell

/-- A read of the runtime's records keeps its value. -/
theorem read_same (same : ∀ x, H.records x → heap x = m x) (span : Span H.records a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (same _ (span.2 n (Nat.lt_succ_self n)))

/-- A method table stays valid while the records stay the same. -/
theorem Table.same (h : C.Table p H m tab) (same : ∀ x, H.records x → heap x = m x) :
    C.Table p H heap tab :=
  ⟨h.1, (read_same same (h.1.2.2.field 24 8 (by decide))).trans h.2⟩

private theorem probe_same (same : ∀ x, H.records x → heap x = m x) :
    ∀ (n : Nat) (t : Word), C.Probe p H m b k n t → C.Probe p H heap b k n t := by
  have first {t : Word} (h : Kept p H (slot b k t) 16) :
      readLE heap (slot b k t) 8 = readLE m (slot b k t) 8 := by
    refine read_same same ⟨by have := h.2.2.1; omega, fun i hi => h.2.2.2 i (by omega)⟩
  intro n
  induction n with
  | zero =>
    intro t h
    refine ⟨h.1, h.2.imp (fun e => (first h.1).trans e) fun ⟨e, tab⟩ =>
      ⟨(first h.1).trans e, ?_⟩⟩
    have next : readLE heap (slot b k t + 8) 8 = readLE m (slot b k t + 8) 8 :=
      read_same same (h.1.2.2.field 8 8 (by decide))
    rw [next]
    exact tab.same same
  | succ n ih =>
    intro t h
    exact ⟨h.1, by rw [first h.1]; exact h.2.1, by rw [first h.1]; exact h.2.2.1, ih _ h.2.2.2⟩

/-- The caches stay valid while the records stay the same. -/
theorem Cached.same (h : C.Cached p H m) (same : ∀ x, H.records x → heap x = m x) :
    C.Cached p H heap := by
  intro site mem
  obtain ⟨cell, base, n, probe⟩ := h site mem
  have eq := read_same same cell.2.2
  refine ⟨cell, by rwa [eq], n, ?_⟩
  rw [eq, read_same same base.2.2]
  exact probe_same same n _ probe

end GoAssert

end BtcLean.Impl.ISA
