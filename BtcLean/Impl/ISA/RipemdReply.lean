import BtcLean.Impl.ISA.RipemdState
import BtcLean.Impl.ISA.ShaReply

/-!
  # The RIPEMD-160 primitive effects for a 32-byte input

  Write fills the occupied half of the buffer from the input memory.
  The two counters now both read 32. Sum uses the buffered bytes and
  writes a digest to the caller's empty slice with capacity twenty.
  The machine callers supply the entry, ABI, permissions and capacities.

  Checked claims:
  * Write starts from the initial chaining words and zero pending bytes.
  * Sum computes Lean's RIPEMD-160 on exactly those 32 bytes.
  * Each effect leaves every disjoint read unchanged.
-/

namespace BtcLean.Impl.ISA.Ripemd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {size : Nat}

private def pending (m : Memory) (ctx src : Word) : Memory :=
  fun x => if (x - (ctx + 20)).toNat < 32 then m (src + (x - (ctx + 20))) else m x

private theorem pending_frame (m : Memory) (ctx src : Word) :
    Framed m (pending m ctx src) (ctx + 20) 32 := by
  intro a n gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    simp only [pending, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- The modeled Write accepts the one 32-byte block prefix used by Hash160.
It buffers the incoming bytes and updates both counters. -/
def write (m : Memory) (ctx src len : Word) : Memory :=
  if len = 32 then
    storeLE 8 (storeLE 8 (pending m ctx src) (ctx + 88) len) (ctx + 96) len
  else m

/-- Only the digest object can change during the modeled Write. -/
theorem write_framed (m : Memory) (ctx src len : Word) :
    Framed m (write m ctx src len) ctx 104 := by
  unfold write
  split
  · iterate 2 apply Framed.write (by decide)
    exact fun _ _ gap => pending_frame _ _ _ _ _ (gap.storeField 20 32 (by decide))
  exact fun _ _ _ => rfl

private theorem pendingState (init : Initial m ctx) (src : Word) :
    StateAt (write m ctx src 32) ctx 32 := by
  have keep (off : Word) (gap : ∀ i : Fin 4, 32 ≤ (off + word i.val - 20).toNat) :=
    pending_frame m ctx src _ _ (DisjointRead.atOffsets ctx (src := off) gap)
  obtain ⟨a, b, c, d, e, _⟩ := init
  rw [← BitVec.add_zero ctx] at a
  unfold StateAt
  conv => lhs; lhs; arg 2; rw [← BitVec.add_zero ctx]
  simp (disch := decide) only [write, ite_eq_left, DisjointRead.read_field, readLE_store64,
    keep, and_true]
  exact ⟨a, b, c, d, e⟩

/-- A single 32-byte Write buffers exactly the incoming slice, retaining
the five initial words and making both counters equal 32. -/
theorem Initial.write (init : Initial m ctx) (length : len = word bytes.length)
    (size : bytes.length = 32)
    (input : ∀ j (hj : j < bytes.length), m (src + word j) = bytes[j].toBitVec) :
    Buffered (Ripemd.write m ctx src len) ctx bytes := by
  rw [length, size, show word 32 = 32 from rfl]
  refine ⟨pendingState init src, size, ?_⟩
  intro j hj
  have guard : Framed (pending m ctx src) (Ripemd.write m ctx src 32) (ctx + 88) 16 := by
    unfold Ripemd.write
    rw [ite_eq_left rfl]
    intro a n away
    have lo := away.storeField 0 8 (by decide)
    have hi := away.storeField 8 8 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at lo hi
    erw [hi.read_store, lo.read_store]
  have bound : j < 32 := by omega
  have apart : DisjointRead (ctx + 88) 16 (ctx + 20) 32 :=
    DisjointRead.atOffsets ctx (by decide)
  rw [guard.byte apart bound, pending, BitVec.add_comm (ctx + 20), BitVec.add_sub_cancel]
  have small : (word j).toNat = j := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [small, ite_eq_left bound, input j hj]

/-- The modeled Sum appends to an empty output slice using the
actual pending byte count and input stored in the digest. -/
def sum (m : Memory) (ctx dest : Word) : Memory :=
  let bytes := ShaReply.argument m (ctx + 20) (readLE m (ctx + 88) 8)
  let result := Ripemd160.ripemd160 bytes
  fun x => if h : (x - dest).toNat < 20 then
    (result[(x - dest).toNat]'(by simpa [result, Ripemd160.ripemd160_length] using h)).toBitVec
  else m x

/-- A Sum call changes only its 20 output bytes. -/
theorem sum_framed (m : Memory) (ctx dest : Word) : Framed m (sum m ctx dest) dest 20 := by
  intro a n gap
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    simp only [sum, dite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- Each byte returned by Sum agrees with RIPEMD-160 on the exact
incoming bytes buffered by Write. -/
theorem Buffered.digest (run : Buffered m ctx bytes) (j : Nat)
    (hj : j < (Ripemd160.ripemd160 bytes).length) :
    sum m ctx dest (dest + word j) = (Ripemd160.ripemd160 bytes)[j].toBitVec := by
  obtain ⟨⟨_, _, _, _, _, used, _⟩, size, input⟩ := run
  have raw := ShaReply.reads (len := readLE m (ctx + 88) 8)
    (by rw [used, size]; rfl) (by omega) input
  have fit := hj.trans_le (Ripemd160.ripemd160_length bytes).le
  have off : (dest + word j - dest).toNat = j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [sum, raw, off, dite_eq_left fit]

end BtcLean.Impl.ISA.Ripemd
