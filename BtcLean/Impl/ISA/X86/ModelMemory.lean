import BtcLean.Impl.ISA.GoBumpAlloc
import BtcLean.Impl.ISA.Spend.TxBodyAt
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.ModelCacheObject
import BtcLean.Impl.ISA.X86.ModelImages
import BtcLean.Impl.ISA.X86.OpCheckSigPlace

/-!
  # One example memory on x86-64

  The example has the linked images, a transaction, the two scripts, the
  records and the arena of the bump allocator, the stack bound of one goroutine, and its stack.
  They follow each other in this order.

  Checked claims:
  * All images and all filled words are loaded, readable and outside the
    allocator's records.
  * The goroutine has its stack bound, and the hash functions may set its mark.
  * The memory of the stack is zero.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (Loader)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

/-- The bump allocator. Its records lie behind the images, and its arena lies
between the transaction and the stack. -/
def arena : GoBump writerAssert where
  first := btcdAMD64WriterAssertBase
  last := btcdAMD64TaprootWriterAssertBase
  slot := counter
  cache := 0xfe0010
  table := 0xfe0030
  low := 0x4000000
  size := 0xf1fff800000
  gap := 0x1000
  floor := 0x7a0000000000
  marks := True
  routine := (· = thread)
  cells := rfl
  aligned := by decide
  order := by decide
  stop := by decide

/-- User addresses above the first page can be read. The arena and the stack can be
written, and the images can run. -/
def permissions : Permissions where
  readable x := 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
  writable x := 0x4000000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
  executable x := x.toNat < 0x1000000
  protectedCode _ run write := by have := write.1; omega

/-- The frame of NewEngine. -/
def old : Word := 0x7d0000000000

/-- What the caller relies on: everything below the arena except for the
allocator's records, the stack bound of the goroutine, and the upper part of the frame. -/
def live (x : Word) : Prop :=
  (x.toNat < 0x4000000 ∧ ¬arena.Record x) ∨
    0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000 ∨
      0x7d0000000048 ≤ x.toNat ∧ x.toNat < 0x7d0000000128

/-- The stack bound of the goroutine. -/
def stackLimit : Word := 0x7a0000001000

/-- The first memory without the stack bound. Above the transaction it holds only the two fields
of the signature cache. -/
def plain (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8) : Memory := fun x =>
  if x.toNat < 0x4000000 then Spend.TxFixture.memory body i input sig pk segments x
  else Segment.loadWith (fun _ => 0) keeperParts x

/-- The first memory. -/
def start (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8) : Memory :=
  Btcd.RiscV.store64 (plain body i input sig pk) (thread + 16) stackLimit

/-- The transaction and the scripts fit in the memory. -/
abbrev Fits (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8) : Prop :=
  Loader (start body i input sig pk) body i input sig pk segments

variable {P : Word → Prop} {body : TxBody} {i n k : Nat} {input : TxIn} {sig pk : List UInt8}
  {a b x : Word} {seg : Segment} {t : Word × Array (BitVec 8)}

/-- An interval of addresses. -/
theorem interval (fits : a.toNat + n ≤ 2 ^ 64)
    (all : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → P x) : Span P a n := by
  refine ⟨fits, fun i hi => all _ ?_ ?_⟩ <;>
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- Two intervals that follow each other do not overlap. -/
theorem apart (one : a.toNat + n ≤ 2 ^ 64) (two : b.toNat + k ≤ 2 ^ 64)
    (gap : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : DisjointRead a n b k := by
  intro i hi
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every address with a permission is a user address. -/
theorem user : Canonical permissions := by
  rintro x (h | h | h)
  · exact h.2
  · exact h.2
  exact Nat.lt_trans h (by decide)

/-- A byte below the arena and outside the records never changes. -/
theorem lasting (low : x.toNat < 0x4000000) (free : ¬arena.Record x) : Lasting live old x := by
  refine ⟨.inl ⟨low, free⟩, ?_⟩
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
  omega


/-- A byte of the linked program. It lies between the scripts and the table of inputs. -/
def Rooted (x : Word) : Prop := 0xf000 ≤ x.toNat ∧ x.toNat < 0x1000000 ∧ ¬arena.Record x

/-- The linked program never changes. -/
theorem rooted_lasting (h : Rooted x) : Lasting live old x :=
  lasting (h.2.1.trans (by decide)) h.2.2

/-- The records lie in a gap between the images and in a gap behind them. -/
theorem records (h : arena.Record x) : 0xf9bc40 ≤ x.toNat ∧ x.toNat < 0xf9bc48 ∨
    0xf9c020 ≤ x.toNat ∧ x.toNat < 0xf9c028 ∨ 0xfe0000 ≤ x.toNat ∧ x.toNat < 0xfe0050 := by
  have one : arena.first.toNat = 0xf9bc40 := by decide
  have two : arena.last.toNat = 0xf9c020 := by decide
  have three : arena.slot.toNat = 0xfe0000 := by decide
  have four : arena.cache.toNat = 0xfe0010 := by decide
  have five : arena.table.toNat = 0xfe0030 := by decide
  unfold GoBump.Record at h
  omega

/-- The stack bound of the goroutine never changes. -/
theorem lasting_guard (bound : 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) :
    Lasting live old x := by
  refine ⟨.inr (.inl bound), ?_⟩
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
  omega

/-- A lasting byte lies below the arena or in the stack bound. -/
theorem lasting_low (h : Lasting live old x) :
    (x.toNat < 0x4000000 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∧
      ¬arena.Record x := by
  obtain ⟨low | bound | high, away⟩ := h
  · exact ⟨.inl low.1, low.2⟩
  · refine ⟨.inr bound, fun mine => ?_⟩
    have := records mine
    omega
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl] at away
  omega

/-- The stack bound of the goroutine ends where the stack starts. -/
theorem guard_at : (thread + 16).toNat = 0x79fffffffff8 := by decide

/-- It never changes. -/
theorem guard_held : Span (Lasting live old) (thread + 16) 8 :=
  interval (by decide) fun x lo hi => by
    rw [guard_at] at lo hi
    exact lasting_guard ⟨lo, hi⟩

/-- It can be read. -/
theorem guard_read : UserSpan permissions.readable (thread + 16) 8 :=
  interval (by decide) fun x lo hi => by
    rw [guard_at] at lo hi
    change _ ∧ 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega

/-- It lies outside the stack. -/
theorem guard_apart (high : 0x7a0000000000 ≤ b.toNat) (fits : b.toNat + k ≤ 2 ^ 64) :
    DisjointRead b k (thread + 16) 8 :=
  apart fits (by decide) (.inr (by rw [guard_at]; omega))

/-- The first memory has the stack bound. -/
theorem start_guard : readLE (start body i input sig pk) (thread + 16) 8 = stackLimit :=
  Btcd.RiscV.readLE_store64 _ _ _

/-- The byte that the hash functions set lies in the free part of the stack. -/
theorem guard_mark : arena.heap.Marked permissions thread stackLimit.toNat := by
  refine ⟨by decide, ?_, ?_, rfl⟩
  · change 0x1000 ≤ (thread + 216).toNat ∧ (thread + 216).toNat < 2 ^ 47
    decide
  change 0x4000000 ≤ (thread + 216).toNat ∧ (thread + 216).toNat < 2 ^ 47
  decide

/-- The other bytes of the first memory. -/
theorem start_plain (away : x.toNat < 0x79fffffffff8 ∨ 0x7a0000000000 ≤ x.toNat) :
    start body i input sig pk x = plain body i input sig pk x := by
  unfold start Btcd.RiscV.store64 Btcd.RiscV.storeLE
  dsimp only
  refine ite_eq_right ?_
  have := x.isLt
  rw [BitVec.toNat_sub, guard_at]
  omega

/-- The memory below the arena has the transaction, the scripts and the images. -/
theorem start_low (low : x.toNat < 0x4000000) :
    start body i input sig pk x = Spend.TxFixture.memory body i input sig pk segments x :=
  (start_plain (.inl (by omega))).trans (ite_eq_left low)

/-- A range below the arena that misses the records and the first page. -/
def Low (a : Word) (n : Nat) : Prop :=
  (0x1000 ≤ a.toNat ∧ a.toNat + n ≤ 0xf9bc40) ∨ (0xf9bc48 ≤ a.toNat ∧ a.toNat + n ≤ 0xf9c020) ∨
    (0xf9c028 ≤ a.toNat ∧ a.toNat + n ≤ 0xfe0000) ∨
      (0xfe0050 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000000)

/-- The images lie outside the records. -/
theorem symbol_low (mem : t ∈ code ++ data) : Low t.1 t.2.size := by
  have all : (code ++ data).all (fun t => decide (
      (0x1000 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xf9bc40) ∨
        (0xf9bc48 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xf9c020) ∨
          (0xf9c028 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xfe0000) ∨
            (0xfe0050 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0x4000000))) = true := by
    decide +kernel
  have one := List.all_eq_true.mp all t mem
  rw [decide_eq_true_eq] at one
  exact one

/-- A range outside the records is an input. -/
theorem Low.held (low : Low a n) :
    Span (fun x => permissions.readable x ∧ Lasting live old x) a n := by
  unfold Low at low
  refine interval (by omega) fun x lo hi => ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega,
    lasting (by omega) fun mine => ?_⟩
  have := records mine
  omega

/-- It can be read. -/
theorem Low.read (low : Low a n) : UserSpan permissions.readable a n :=
  low.held.mono fun _ h => ⟨h.1.2, h.1⟩

/-- It is live. -/
theorem Low.live (low : Low a n) : Span live a n := low.held.mono fun _ h => h.2.1

/-- It lies outside the arena and the stack. -/
theorem Low.apart (low : Low a n) (high : 0x4000000 ≤ b.toNat) (fits : b.toNat + k ≤ 2 ^ 64) :
    DisjointRead b k a n := by
  unfold Low at low
  exact Model.apart fits (by omega) (.inr (by omega))

/-- The bytes of each segment. -/
theorem loaded (l : Fits body i input sig pk) (mem : seg ∈ segments) (j : Nat)
    (lt : j < seg.size) : start body i input sig pk (seg.start + word j) = seg.byte j := by
  have bound := ((Spend.TxFixture.before fits).2.2 seg mem).2
  change _ ≤ 0x1000000 at bound
  have low : (seg.start + word j).toNat < 0x4000000 := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [start_low low]
  exact Segment.installedWith l.front (List.mem_append_right _ (List.mem_append_left _ mem)) j lt

/-- The value of each filled word. -/
theorem word_loaded (l : Fits body i input sig pk) {v : Word}
    (mem : Segment.field a v ∈ segments) : readLE (start body i input sig pk) a 8 = v := by
  have bytes : ∀ j : Nat, j < 8 → start body i input sig pk (a + word j) =
      (v >>> (8 * j)).truncate 8 := loaded l mem
  have same : Btcd.RiscV.store64 (start body i input sig pk) a v = start body i input sig pk := by
    funext x
    unfold Btcd.RiscV.store64 Btcd.RiscV.storeLE
    dsimp only
    split
    · rename_i fit
      have h := bytes _ fit
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at h
      exact h.symm
    rfl
  exact same ▸ Btcd.RiscV.readLE_store64 (start body i input sig pk) a v

/-- The opcode tables hold their linked values. -/
theorem tables (l : Fits body i input sig pk) : LiveTables (start body i input sig pk)
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine Tokenizer.live_amd64 (word_loaded l (field_mem ?_)) (fun n hn j hj => ?_)
    (loaded l (symbol_mem (t := (btcdAMD64SuccessBase, btcdAMD64Success)) ?_))
  · exact .tail _ (.tail _ (.head _))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := loaded l (seg := .table btcdAMD64OpcodesBase btcdAMD64Opcodes)
      (field_mem (.tail _ (.head _))) (n * 32 + j)
      (show n * 32 + j < btcdAMD64Opcodes.size * 32 by omega)
    dsimp only [Segment.table] at h
    rwa [show (n * 32 + j) / 32 = n by omega, show (n * 32 + j) % 32 = j by omega] at h
  exact List.mem_append_right _ (by simp [data, constants])

/-- The memory above the transaction, apart from the fields of the signature cache and the stack
bound. -/
theorem high_zero (high : 0x4000000 ≤ a.toNat) (fits : a.toNat + n ≤ 2 ^ 64)
    (away : a.toNat + n ≤ 0x790000001000 ∨ 0x790000001010 ≤ a.toNat)
    (free : a.toNat + n ≤ 0x79fffffffff8 ∨ 0x7a0000000000 ≤ a.toNat := by decide) :
    readLE (start body i input sig pk) a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pos : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [readLE, ih (by omega) (by omega) (by omega), start_plain (by omega), plain,
      ite_eq_right (by omega), keeper_outside (by omega)]
    simp

/-- A range between the scripts and the table of inputs that misses the records. -/
theorem Low.root (low : Low a n) (base : 0xf000 ≤ a.toNat) (top : a.toNat + n ≤ 0x1000000) :
    Span (fun x => permissions.readable x ∧ Rooted x) a n := by
  unfold Low at low
  refine interval (by omega) fun x lo hi =>
    ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, by omega, by omega, fun mine => ?_⟩
  have := records mine
  omega

/-- The images lie in this range. -/
theorem symbol_root (mem : t ∈ code ++ data) :
    Span (fun x => permissions.readable x ∧ Rooted x) t.1 t.2.size :=
  (symbol_low mem).root ((Spend.TxFixture.before fits).2.2 _ (symbol_mem mem)).1
    ((Spend.TxFixture.before fits).2.2 _ (symbol_mem mem)).2

/-- Linked code. The inputs are only the bytes of the linked program. -/
theorem linked_root (l : Fits body i input sig pk) (mem : t ∈ code) :
    Linked permissions Rooted (start body i input sig pk) t := by
  have all := symbol_mem (List.mem_append_left data mem)
  refine ⟨?_, (symbol_root (List.mem_append_left data mem)).mono fun _ h => h.2, loaded l all⟩
  have low := code_low t mem
  exact interval (by omega) fun x lo hi => ⟨by omega, show x.toNat < 0x1000000 by omega⟩

/-- Linked constants. The inputs are only the bytes of the linked program. -/
theorem constant_root (l : Fits body i input sig pk) (mem : t ∈ data) :
    Constant permissions Rooted (start body i input sig pk) t := by
  have clean := symbol_root (List.mem_append_right code mem)
  exact ⟨clean.mono fun _ h => h.1, clean.mono fun _ h => h.2,
    loaded l (symbol_mem (List.mem_append_right _ mem))⟩

/-- Linked code. -/
theorem linked (l : Fits body i input sig pk) (mem : t ∈ code) :
    Linked permissions (Lasting live old) (start body i input sig pk) t :=
  (linked_root l mem).steady fun _ h => ⟨rooted_lasting h, rfl⟩

/-- Linked constants. -/
theorem constant (l : Fits body i input sig pk) (mem : t ∈ data) :
    Constant permissions (Lasting live old) (start body i input sig pk) t :=
  (constant_root l mem).steady fun _ h => ⟨rooted_lasting h, rfl⟩

end BtcLean.Impl.ISA.X86.Model
