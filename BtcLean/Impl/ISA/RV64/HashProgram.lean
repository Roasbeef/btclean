import BtcLean.Impl.ISA.RV64.GoHash160.Program
import BtcLean.Impl.ISA.RV64.GoSha1.Program

/-!
  # The code of btcd's hash functions in the RV64 program

  Checked claims:
  * The code stays in place after every change of writable bytes.
  * The code can be loaded under permissions that let the program write more bytes, and then it
    is loaded under the smaller permissions, too.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- Under `q` the program may run and read the same bytes as under `p`, or fewer, and it may
write the same bytes or more. -/
structure Permissions.Looser (p q : Permissions) : Prop where
  /-- The bytes that can run. -/
  run : ∀ x, q.executable x → p.executable x
  /-- The bytes that can be read. -/
  read : ∀ x, q.readable x → p.readable x
  /-- The bytes that can be written. -/
  write : ∀ x, p.writable x → q.writable x

/-- The code and the data of all hash functions in memory. -/
structure HashProgram (p : Permissions) (m : Memory) : Prop where
  /-- Hash160, SHA-256 and RIPEMD-160. -/
  hash160 : GoHash160.Program p m
  /-- SHA-1. -/
  sha1 : GoSha1.Program p m

variable {p q : Permissions} {m heap : Memory}

/-- The program stays in place. -/
theorem HashProgram.frozen (h : HashProgram p m) (keep : Frozen p m heap) :
    HashProgram p heap := ⟨h.hash160.frozen keep, h.sha1.frozen keep⟩

section

variable (loose : p.Looser q)

include loose

private theorem text {base : Word} {n : Nat} (h : TextAccess q base n) : TextAccess p base n :=
  ⟨h.1, h.2.mono loose.run⟩

private theorem shown {al : Nat} {r : Word × Nat} (h : Shown q.readable al r) :
    Shown p.readable al r := ⟨h.aligned, h.read.mono loose.read⟩

private theorem fixed {r : Word × Nat} (h : Fixed q.writable r) : Fixed p.writable r :=
  fun x hit write => h x hit (loose.write x write)

private theorem linked {κ : Type} {images : κ → CodeImage} (h : Linked q images m) :
    Linked p images m := fun k => ⟨(h k).1, text loose (h k).2⟩

/-- The program is loaded under the smaller permissions. -/
theorem HashProgram.within (h : HashProgram q m) : HashProgram p m where
  hash160 := {
    code := linked loose h.hash160.code
    sha := {
      methods := linked loose h.hash160.sha.methods
      block := {
        code := ⟨h.hash160.sha.block.code.1, h.hash160.sha.block.code.2.mono loose.run⟩
        table := shown loose h.hash160.sha.block.table
        tableFixed := fixed loose h.hash160.sha.block.tableFixed
        tableValue := h.hash160.sha.block.tableValue }
      move := ⟨h.hash160.sha.move.1, text loose h.hash160.sha.move.2⟩ }
    ripemd := {
      methods := linked loose h.hash160.ripemd.methods
      block := {
        code := ⟨h.hash160.ripemd.block.code.1, h.hash160.ripemd.block.code.2.mono loose.run⟩
        table := shown loose h.hash160.ripemd.block.table
        tableFixed := fixed loose h.hash160.ripemd.block.tableFixed
        tableValue := h.hash160.ripemd.block.tableValue }
      move := ⟨h.hash160.ripemd.move.1, text loose h.hash160.ripemd.move.2⟩ } }
  sha1 := {
    methods := linked loose h.sha1.methods
    block := ⟨h.sha1.block.1, h.sha1.block.2.mono loose.run⟩
    move := ⟨h.sha1.move.1, text loose h.sha1.move.2⟩
    flag := shown loose h.sha1.flag
    flagFixed := fixed loose h.sha1.flagFixed
    off := h.sha1.off }

end

end BtcLean.Impl.ISA.RV64
