import BtcLean.Impl.ISA.RV64.CoreShortHash.Program

/-!
  # The hash functions with more permissions

  The code of the signature cache may also use its table. It runs the hash
  functions with these permissions.

  Checked claims:
  * The facts about the code and the data of the hash functions hold with more
    permissions if the program could not read the bytes that it may now write.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Symbolic

variable {q p : Permissions} {cell : Word} {m : Memory} {r : Word × Nat} {al : Nat}
  {h : ShortHash}

/-- A range that can be read. -/
private theorem shown (le : q.Within p) (own : Shown q.readable al r) : Shown p.readable al r :=
  ⟨own.aligned, own.read.mono le.2.1⟩

/-- A range that is never written. -/
private theorem fixed (fresh : ∀ x, q.readable x → p.writable x → q.writable x)
    (own : Shown q.readable al r) (same : Fixed q.writable r) : Fixed p.writable r := by
  intro x hit write
  have at_ : r.1 + BitVec.ofNat 64 (x - r.1).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact same x hit (fresh x (at_ ▸ own.read.2 _ hit) write)

/-- SHA-256. -/
theorem CoreSha256.Program.extend (prog : CoreSha256.Program q cell m) (le : q.Within p)
    (fresh : ∀ x, q.readable x → p.writable x → q.writable x)
    (low : ∀ x, p.readable x → x.toNat < 2 ^ 56) : CoreSha256.Program p cell m where
  methods k := ⟨(prog.methods k).1, (prog.methods k).2.1, (prog.methods k).2.2.mono le.1⟩
  transform := ⟨prog.transform.1, prog.transform.2.mono le.1⟩
  pointer := shown le prog.pointer
  pointerFixed := fixed fresh prog.pointer prog.pointerFixed
  pointerValue := prog.pointerValue
  slot := shown le prog.slot
  slotFixed := fixed fresh prog.slot prog.slotFixed
  slotValue := prog.slotValue
  guard := shown le prog.guard
  guardFixed := fixed fresh prog.guard prog.guardFixed
  table := shown le prog.table
  tableFixed := fixed fresh prog.table prog.tableFixed
  tableValue := prog.tableValue
  low := low

/-- SHA-1 and RIPEMD-160. -/
theorem CoreShortHash.Program.extend (prog : CoreShortHash.Program h q cell m) (le : q.Within p)
    (fresh : ∀ x, q.readable x → p.writable x → q.writable x)
    (low : ∀ x, p.readable x → x.toNat < 2 ^ 56) : CoreShortHash.Program h p cell m where
  common := prog.common.extend le fresh low
  methods k := ⟨(prog.methods k).1, (prog.methods k).2.1, (prog.methods k).2.2.mono le.1⟩
  block := ⟨prog.block.1, prog.block.2.mono le.1⟩
  table := shown le prog.table
  tableFixed := fixed fresh prog.table prog.tableFixed
  tableValue := prog.tableValue

end BtcLean.Impl.ISA.RV64
