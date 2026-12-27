import BtcLean.Impl.ISA.X86.Blind
import BtcLean.Impl.ISA.X86.CoreSha256.Program
import BtcLean.Impl.ISA.X86.CoreShortHash.Program

/-!
  # The hash functions with more permissions on x86-64

  The code of the signature cache may also use its table. It runs the hash
  functions with these permissions.

  Checked claims:
  * The facts about the code and the data of the hash functions hold with more
    permissions if the program could not read the bytes that it may now write.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {q p : Permissions} {fs : Word} {m : Memory} {r : Word × Nat} {al : Nat} {h : ShortHash}

/-- A range that can be read. -/
private theorem shown (le : q.Within p) (own : Shown (reads q) al r) : Shown (reads p) al r :=
  ⟨own.aligned, UserSpan.mono own.read le.2.1⟩

/-- A range that is never written. -/
private theorem fixed (fresh : ∀ x, q.readable x → p.writable x → q.writable x)
    (own : Shown (reads q) al r) (same : Fixed (writes q) r) : Fixed (writes p) r := by
  intro x hit write
  have at_ : r.1 + BitVec.ofNat 64 (x - r.1).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact same x hit ⟨write.1, fresh x (at_ ▸ own.read.2 _ hit).2 write.2⟩

/-- SHA-256. -/
theorem CoreSha256.Program.extend (prog : CoreSha256.Program q fs m) (le : q.Within p)
    (fresh : ∀ x, q.readable x → p.writable x → q.writable x) : CoreSha256.Program p fs m where
  methods k := ⟨(prog.methods k).1, UserSpan.mono (prog.methods k).2 le.1⟩
  transform := ⟨prog.transform.1, UserSpan.mono prog.transform.2 le.1⟩
  pointer := shown le prog.pointer
  pointerFixed := fixed fresh prog.pointer prog.pointerFixed
  pointerValue := prog.pointerValue
  initial := shown le prog.initial
  initialFixed := fixed fresh prog.initial prog.initialFixed
  initial0 := prog.initial0
  initial8 := prog.initial8
  initial16 := prog.initial16
  initial24 := prog.initial24
  guard := shown le prog.guard
  guardFixed := fixed fresh prog.guard prog.guardFixed
  table := shown le prog.table
  tableFixed := fixed fresh prog.table prog.tableFixed
  tableValue := prog.tableValue

/-- SHA-1 and RIPEMD-160. -/
theorem CoreShortHash.Program.extend (prog : CoreShortHash.Program h q fs m) (le : q.Within p)
    (fresh : ∀ x, q.readable x → p.writable x → q.writable x) :
    CoreShortHash.Program h p fs m where
  methods k := ⟨(prog.methods k).1, UserSpan.mono (prog.methods k).2 le.1⟩
  block := ⟨prog.block.1, UserSpan.mono prog.block.2 le.1⟩
  guard := shown le prog.guard
  guardFixed := fixed fresh prog.guard prog.guardFixed
  initial := shown le prog.initial
  initialFixed := fixed fresh prog.initial prog.initialFixed
  initial0 := prog.initial0
  initial8 := prog.initial8
  table := shown le prog.table
  tableFixed := fixed fresh prog.table prog.tableFixed
  tableValue := prog.tableValue

end BtcLean.Impl.ISA.X86
