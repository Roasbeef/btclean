import BtcLean.Impl.ISA.RV64.WideLooser
import BtcLean.Impl.ISA.X86.GoHash160.Program
import BtcLean.Impl.ISA.X86.GoSha1.Program

/-!
  # The code of btcd's hash functions in the x86-64 program

  SHA-1 reads the address of the goroutine from the storage of the thread, because it calls an
  assembly function. The word lies directly below the thread base.

  Checked claims:
  * The code stays in place after every change of writable bytes.
  * The code can be loaded under permissions that let the program write more bytes, and then it
    is loaded under the smaller permissions, too.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The word of the thread with the address of its goroutine. -/
abbrev threadSlot (fs : Word) : Word × Nat := (fs + 18446744073709551608#64, 8)

/-- The code and the data of all hash functions in memory. The thread base is `fs`, and the
thread runs the goroutine `g`. -/
structure HashProgram (p : Permissions) (fs g : Word) (m : Memory) : Prop where
  /-- Hash160, SHA-256 and RIPEMD-160. -/
  hash160 : GoHash160.Program p m
  /-- SHA-1. -/
  sha1 : GoSha1.Program p m
  /-- The word of the thread can be read. -/
  slot : Shown (reads p) 8 (threadSlot fs)
  /-- It is never written. -/
  slotFixed : Fixed (writes p) (threadSlot fs)
  /-- It has the address of the goroutine. -/
  routine : readLE m (threadSlot fs).1 8 = g

variable {p q : Permissions} {m heap : Memory} {fs g : Word}

/-- The program stays in place. -/
theorem HashProgram.frozen (h : HashProgram p fs g m) (keep : Frozen (user p) m heap) :
    HashProgram p fs g heap :=
  { h with
    hash160 := h.hash160.frozen keep
    sha1 := h.sha1.frozen keep
    routine := (keep.read (p := user p) h.slotFixed).trans h.routine }

section

variable (loose : p.Looser q)

include loose

/-- What the program may write under `p` it may write under `q`. -/
theorem writes_looser {x : Word} (h : writes p x) : writes q x := ⟨h.1, loose.write x h.2⟩

private theorem shown {al : Nat} {r : Word × Nat} (h : Shown (reads q) al r) :
    Shown (reads p) al r := ⟨h.aligned, h.read.mono fun x l => ⟨l.1, loose.read x l.2⟩⟩

private theorem fixed {r : Word × Nat} (h : Fixed (writes q) r) : Fixed (writes p) r :=
  fun x hit write => h x hit (writes_looser loose write)

private theorem text {P : Word → Prop} {base : Word} {n : Nat}
    (h : Span (fun x => P x ∧ q.executable x) base n) :
    Span (fun x => P x ∧ p.executable x) base n := h.mono fun x l => ⟨l.1, loose.run x l.2⟩

private theorem linked {κ : Type} {images : κ → CodeImage} (h : Linked q images m) :
    Linked p images m := fun k => ⟨(h k).1, text loose (h k).2⟩

/-- The program is loaded under the smaller permissions. -/
theorem HashProgram.within (h : HashProgram q fs g m) : HashProgram p fs g m where
  hash160 := {
    code := linked loose h.hash160.code
    sha := {
      methods := linked loose h.hash160.sha.methods
      block := {
        code := ⟨h.hash160.sha.block.code.1, text loose h.hash160.sha.block.code.2⟩
        table := shown loose h.hash160.sha.block.table
        tableFixed := fixed loose h.hash160.sha.block.tableFixed
        tableValue := h.hash160.sha.block.tableValue }
      move := ⟨h.hash160.sha.move.1, text loose h.hash160.sha.move.2⟩
      cpu := shown loose h.hash160.sha.cpu
      cpuFixed := fixed loose h.hash160.sha.cpuFixed
      noAVX2 := h.hash160.sha.noAVX2
      noSHA := h.hash160.sha.noSHA }
    ripemd := {
      methods := linked loose h.hash160.ripemd.methods
      block := {
        code := ⟨h.hash160.ripemd.block.code.1, text loose h.hash160.ripemd.block.code.2⟩
        table := shown loose h.hash160.ripemd.block.table
        tableFixed := fixed loose h.hash160.ripemd.block.tableFixed
        tableValue := h.hash160.ripemd.block.tableValue }
      move := ⟨h.hash160.ripemd.move.1, text loose h.hash160.ripemd.move.2⟩ } }
  sha1 := {
    methods := linked loose h.sha1.methods
    block := ⟨h.sha1.block.1, text loose h.sha1.block.2⟩
    move := ⟨h.sha1.move.1, text loose h.sha1.move.2⟩
    cpu := shown loose h.sha1.cpu
    cpuFixed := fixed loose h.sha1.cpuFixed
    noAVX2 := h.sha1.noAVX2
    noSHA := h.sha1.noSHA
    fips := shown loose h.sha1.fips
    fipsFixed := fixed loose h.sha1.fipsFixed
    noFips := h.sha1.noFips }
  slot := shown loose h.slot
  slotFixed := fixed loose h.slotFixed
  routine := h.routine

end

end BtcLean.Impl.ISA.X86
