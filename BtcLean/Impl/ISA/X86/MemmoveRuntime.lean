import BtcLean.Impl.ISA.X86.Memmove
import BtcLean.Impl.ISA.X86.GetOpRuntime

/-!
  # The resolved x86-64 byte copy

  The linked helper uses this import for two or more bytes. Its
  destination is fresh and its source and return slot stay live.

  Checked claims:
  * The stub reaches the library with the requested arguments.
  * Given a response satisfying the SysV copy contract, the destination
    contains the pre-call source bytes and the live bytes survive.
-/

namespace BtcLean.Impl.ISA.X86.Memmove

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)

variable {base bias fn fs : Word} {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}

open BtcLean.Impl.ISA.Tokenizer (word)

/-- The loader has resolved the linked slot to a canonical library entry. -/
def Resolved (p : Permissions) (bias fn : Word) (m : Memory) : Prop :=
  Mapped (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT m ∧
  UserSpan p.executable (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
  UserSpan p.readable (bias + coreAMD64MemmoveSlot) 8 ∧
  readLE m (bias + coreAMD64MemmoveSlot) 8 = fn ∧ fn.toNat < 2 ^ 47

/-- The copy reads a legal push and writes a separate destination.
The caller has already pushed a readable, canonical return address. -/
def Request (p : Permissions) (live : Word → Prop) (fn : Word) (n : Nat) (s : State) : Prop :=
  s.pc = fn ∧ fn.toNat < 2 ^ 47 ∧ (s.regs 4).toNat % 16 = 8 ∧
  UserSpan p.readable (s.regs 4) 8 ∧ Span live (s.regs 4) 8 ∧
  (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47 ∧
  1 < n ∧ n ≤ 520 ∧ s.regs 2 = word n ∧
  UserSpan p.readable (s.regs 6) n ∧ Span live (s.regs 6) n ∧
  UserSpan p.writable (s.regs 7) n ∧ Span (fun a => ¬live a) (s.regs 7) n

/-- The library returns the destination, copies every source byte
and preserves the caller's live memory and saved registers. -/
def Moved (live : Word → Prop) (n : Nat) (s t : State) : Prop :=
  GetOp.Resumes live s t ∧ t.regs 0 = s.regs 7 ∧
    ∀ i, i < n → t.mem (s.regs 7 + word i) = s.mem (s.regs 6 + word i)

/-- A valid request at the resolved entry admits a finite copy response. -/
def Runtime (p : Permissions) (live : Word → Prop) (fn : Word)
    (response : State → Option State) : Prop :=
  ∀ n s, Request p live fn n s → ∃ t, response s = some t ∧ Moved live n s t

/-- A checked trace reaches the copy response at the given call site. -/
def Via (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (fn link sp src dst : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call, CheckedTrace p s call ∧ Request p live fn n call ∧
    call.regs 4 = sp ∧ readLE call.mem sp 8 = link ∧ call.regs 7 = dst ∧ call.regs 6 = src ∧
    response call = some t ∧ Moved live n call t

variable {live : Word → Prop} {response : State → Option State} {n : Nat}

/-- The trace may start before the caller enters the import stub. -/
theorem Via.prepend {link sp src dst : Word} {s t u : State}
    (via : Via p live response fn link sp src dst n t u) (path : CheckedTrace p s t) :
    Via p live response fn link sp src dst n s u := by
  obtain ⟨call, run, rest⟩ := via
  exact ⟨call, path.trans run, rest⟩

private theorem changePC {x y : Word} {t : State}
    (h : Moved live n ⟨x, r, f, m, fs⟩ t) : Moved live n ⟨y, r, f, m, fs⟩ t := by
  unfold Moved GetOp.Resumes at h ⊢
  exact h

/-- The resolved jump leads to a response copying the requested bytes
and returning to the link in the original stack slot. -/
theorem invoke (loaded : Resolved p bias fn m) (runtime : Runtime p live fn response)
    (aligned : (r 4).toNat % 16 = 8) (access : UserSpan p.readable (r 4) 8)
    (slot : Span live (r 4) 8) (valid : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (len : r 2 = word n) (bulk : 1 < n) (bound : n ≤ 520)
    (read : UserSpan p.readable (r 6) n) (source : Span live (r 6) n)
    (write : UserSpan p.writable (r 7) n) (free : Span (fun a => ¬live a) (r 7) n) :
    ∃ t, Via p live response fn (readLE m (r 4) 8) (r 4) (r 6) (r 7) n
          ⟨bias + coreAMD64MemmovePLTBase, r, f, m, fs⟩ t ∧
        Moved live n ⟨bias + coreAMD64MemmovePLTBase, r, f, m, fs⟩ t := by
  obtain ⟨image, exec, addr, value, low⟩ := loaded
  have path := arrives (r := r) (f := f) (fs := fs) image exec addr value low
  have req : Request p live fn n ⟨fn, r, f, m, fs⟩ :=
    ⟨rfl, low, aligned, access, slot, valid, bulk, bound, len, read, source, write, free⟩
  obtain ⟨t, reply, moved⟩ := runtime n _ req
  refine ⟨t, ⟨_, path, req, rfl, rfl, rfl, rfl, reply, moved⟩, ?_⟩
  exact changePC (x := fn) (y := bias + coreAMD64MemmovePLTBase) moved

end BtcLean.Impl.ISA.X86.Memmove
