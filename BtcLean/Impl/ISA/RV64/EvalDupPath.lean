import BtcLean.Impl.ISA.RV64.EvalDupFilled

/-!
  # The RV64 OP_DUP path to the insertion helper

  The inherited items fill the vector. The original top slot must
  remain readable until the handler has made a complete copy.

  Checked claims:
  * The helper receives the original bytes in the temporary.
  * Its insertion point is the original end, and all other live
    reads outside the temporary retain their entry values.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

/-- Only the allocation and, for longer items, memmove intervene
between OP_DUP entry and the linked stack growth call. -/
def ToGrowth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ allocated copied, Numeric.ViaNew p live response (base + 0x20f6be) (base + 4672)
    sp (word n) ptr s allocated ∧ ViaCopy p live response base fn sp buf ptr n allocated copied ∧
    CheckedTrace p copied t

/-- The allocation, copy and header writes preserve every
executable image protected across the calls. -/
theorem ToGrowth.mapped {a : Word} {code : Array (BitVec 8)}
    (path : ToGrowth p live response base fn sp buf ptr n s t)
    (image : Text.Mapped a code s.mem) (exec : TextAccess p a code.size)
    (keep : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, alloc, data, trace⟩ := path
  have loaded := alloc.mapped image exec keep
  apply trace.mapped _ exec.2
  unfold ViaCopy at data
  split at data
  · exact data.mapped loaded exec.2
  obtain ⟨_, steps, _, _, _, _, _, _, back, _⟩ := data
  exact back.2.2.mapped keep (steps.mapped loaded exec.2)

/-- The library binding stays live through the temporary stores
and the allocator response when the payload needs memmove. -/
def Library (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead sp 1744 (bias + coreRV64MemmoveSlot) 8 ∧ Memmove.Runtime p live fn response

/-- A full nonempty stack reaches the linked growth entry with a
fresh complete copy in the temporary and the old item intact. -/
theorem Temporary.reachGrowth
    (env : Temporary p live (bias + coreRV64EvalScriptBase) r m slot buf bytes array)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (runtime : Allocate p live response (bias + coreRV64EvalScriptBase) (r 2) bytes.length
      ⟨bias + coreRV64EvalScriptBase + 4600, r, m⟩)
    (lib : Library p live response bias fn (r 2) bytes.length m) :
    let base := bias + coreRV64EvalScriptBase
    ∃ ptr t, ToGrowth p live response base fn (r 2) buf ptr bytes.length
        ⟨base + 4600, r, m⟩ t ∧
      Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length ∧
      t.pc = base + -0x4b752 ∧ t.regs 1 = base + 4752 ∧ t.regs 10 = r 9 ∧
      t.regs 11 = slot + 24 ∧ t.regs 12 = r 2 + 648 ∧ Held r t.regs ∧
      Heap.Preserved live (r 2 + 648) 24 m t.mem ∧
      Output.Holds t.mem (r 2 + 648) ptr (ptr + word bytes.length) bytes := by
  obtain ⟨ptr, s, alloc, fresh, pc, held, cursor, dest, keep, header⟩ :=
    env.allocate pos bound runtime
  have mapped := alloc.mapped env.image env.exec env.code
  have head := env.header.after (out := s.mem) fun i hi =>
    keep _ _ (env.obj.field i 8 hi) ((env.outside.storeField 648 24 (by decide)).field i 8 hi)
  have item := env.item.1.after (out := s.mem) fun i hi =>
    keep _ _ (env.protect.field i 8 hi) ((env.separate.storeField 648 24 (by decide)).field i 8 hi)
  have resolved : 1 < bytes.length →
      Memmove.Resolved p bias fn s.mem ∧ Memmove.Runtime p live fn response := by
    intro many
    obtain ⟨⟨image, ex, read, value, even⟩, stub, cell, gap, service⟩ := lib many
    exact ⟨⟨alloc.mapped image ex stub, ex, read,
      (keep _ _ cell (gap.storeField 648 24 (by decide))).trans value, even⟩, service⟩
  obtain ⟨t, path, atCopy⟩ :=
    transfer mapped env.exec env.stack env.sa head.2.1 head.2.2 env.access env.wa item.1
      item.2.1 pos bound env.read fresh.2.1 (fresh.apart env.source) held cursor dest
  rw [← pc] at path
  obtain ⟨u, v, copied, keeps, data, steps, site, saved, last, cap, update⟩ :=
    copy path atCopy mapped env.exec env.code env.write env.aligned env.stack env.sa env.obj
      head.2.1 head.2.2 pos bound env.read env.source fresh resolved
  obtain ⟨frame, full⟩ := filled env.frame env.source env.gap fresh keep header keeps
    env.item.2 data update
  have image := steps.mapped (keeps.mapped env.code mapped) env.exec.2
  obtain ⟨w, tail, here, link, stack, endPtr, source, preserved, same⟩ :=
    growCall image env.exec saved last cap
  rw [← site] at tail
  exact ⟨ptr, w, ⟨s, u, alloc, copied, steps.trans tail⟩, fresh, here, link, stack, endPtr,
    source, preserved, same.symm ▸ frame, same.symm ▸ full⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
