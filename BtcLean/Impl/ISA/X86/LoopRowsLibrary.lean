import BtcLean.Impl.ISA.X86.LoopRedeemLibrary
import BtcLean.Impl.ISA.X86.PayToHashSetTable

/-!
  # The library also moves the table of a stack on x86-64

  A P2WSH script can start with more than 1,000 items. Then a function of btcd appends a row to
  a full table, and the runtime must move the table.

  Checked claims:
  * The library that meets all contracts of the loop also moves such a table.
  * The contract also holds for the guarded view of the heap.
  * Every new row costs at most 128 bytes of the heap of the model.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)
open BtcLean.Impl.ISA.X86.Services

variable {p : Permissions}

/-- The runtime of the model appends a row to a full table, and it doubles the table. -/
theorem Services.rows_services {A : GoBump writerAssert} (u : Usable p A) (d : Nat) :
    GrowsRows p (loopLibrary A) A.heap d := by
  intro n I start s e size old one large small type desc table source room
  have count : (s.regs 1).toNat = n := by
    rw [old, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨lined, read, write, free, live, bytes, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 24 * (2 * n)) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 40)])
    u.1 u.2 (room (2 * n) le_rfl) fun i => s.mem (s.regs 0 + word i)
  have quiet : loopReply A s = none := by
    unfold loopReply programReply
    rw [no_taproot (by rw [e.run.pc]; decide), e.run.pc, type]
    rfl
  have reply : next A s = ret s (A.top s.mem) (word (n + 1)) (word (2 * n))
      (A.take s.mem (24 * (2 * n)) fun i => s.mem (s.regs 0 + word i)) := by
    have twice : (2 : BitVec 64) * word n = word (2 * n) := (BitVec.ofNat_mul 2 n).symm
    unfold next
    dsimp only
    rw [e.run.pc]
    iterate 13 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, type, ite_eq_right (by decide), count, size, old, twice,
      show 48 * n = 24 * (2 * n) by omega]
  refine Library.over_pass quiet (Library.over_pass (no_reply e.run.pc (by decide))
    ⟨trivial, ⟨_, rfl⟩, fun t same => ?_⟩)
  obtain rfl : t = _ := same.trans reply
  exact ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, rfl, 2 * n, rfl, ⟨by omega,
    ⟨read, write, free, live⟩, lined, fun i lt => bytes i (by omega)⟩, effect⟩

/-- The contract holds for the guarded view of the heap. -/
theorem GrowsRows.guarded {lib : Library} {H : GoHeap} {d : Nat} (h : GrowsRows p lib H d) :
    GrowsRows p lib (H.guarded writerAssert p) d := by
  intro n I start s e h1 h2 h3 h4 h5 h6 h7 h8 source room
  obtain ⟨ready, reply, all⟩ := h n I start s ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩ h1
    h2 h3 h4 h5 h6 h7 h8 (guarded_source ▸ source) fun k le => (room k le).trans GoHeap.guarded_le
  refine ⟨ready, reply, fun t same => ?_⟩
  obtain ⟨r1, r2, cap, r3, r4, r5⟩ := all t same
  exact ⟨r1, r2, cap, r3, ⟨r4.size, ⟨r4.fresh.read, r4.fresh.write, r4.fresh.free, r4.fresh.live⟩,
    r4.lined, r4.copied⟩, r5.guarded⟩

/-- One row costs at most 128 bytes of a bump allocator, because the table never grows by less
than a quarter. -/
theorem Services.row_price (A : GoBump writerAssert) : RowPrice A.heap 128 := by
  have charge (n : Nat) : A.heap.charge n = 8 * ((n + 7) / 8) := rfl
  exact ⟨fun n cap large low high => by rw [charge]; omega, fun k => by rw [charge]; omega⟩

end BtcLean.Impl.ISA.X86
