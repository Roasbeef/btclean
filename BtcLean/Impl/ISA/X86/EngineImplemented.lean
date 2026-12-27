import BtcLean.Impl.ISA.X86.EngineAgrees
import BtcLean.Impl.ISA.X86.EngineTurned
import BtcLean.Impl.ISA.X86.HashImplemented

/-!
  # NewEngine and Execute with the code of the hash functions on x86-64

  The theorems on btcd's engine take the hash functions from a library that follows their
  contracts. This module replaces the library with the linked code. The statement for the
  caller stays the same, but a run now also passes through the instructions of SHA-1, SHA-256,
  RIPEMD-160 and Hash160, and the remaining library is the Go runtime.

  Checked claims:
  * `Agrees.implements`: if the code of the hash functions is among the inputs of the caller, then
    NewEngine and Execute give the same verdict without any contract for a hash function.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.HashMachine (implement)
open Wide (Forward)

/-- What the caller of btcd sees, as in `Agrees`. All instructions of the pinned binary that a run
reaches after the last answer of `respond` belong to the run, also those of its hash functions. -/
def Implements (p : Permissions) (lib : Library) (live protect I : Word → Prop)
    (respond : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra script cap : Word) (sig : List UInt8) (verdict : Bool) : Prop :=
  (∃ hash vm pair main alt s g, Created hash p live respond old fs vm pair main alt r f m script
      (word sig.length) cap s g ∧ Wide.Leads p lib (invoke s ra) (Judged old ra verdict)) ∨
    (∃ k, Refuses k p live respond old fs r f m verdict) ∨
      RejectedPush p live respond old fs m r f script cap sig verdict ∨
        RejectedEmpty p live respond old fs m r f verdict ∨
          RejectedScript p live protect respond old fs r f m verdict ∨
            ∃ hash vm pair main alt s w g,
              ViaStacks p live respond old fs vm pair main alt r f m s ∧ Rest p respond s w ∧
              w.pc = btcdAMD64NewEngineBase + 2063 ∧
              Wide.Leads p lib w fun t => ∃ x o, x ≠ 0 ∧
                Rested hash I vm pair main alt r x m script (word sig.length) cap t (some g) o ∧
                Wide.Leads p lib (invoke t ra) (Judged old ra verdict)

variable {p q : Permissions} {H : GoHeap} {lib : Library} {live protect I : Word → Prop}
  {respond : State → Option State} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra script cap : Word} {sig : List UInt8} {verdict : Bool}

/-- The call of Execute changes only the slot of the return address. -/
private theorem invoke_same {s : State} {x : Word} (top : s.regs 4 = r 4 + 8)
    (above : r 4 = old + 200) (away : 296 ≤ (x - old).toNat) (same : s.mem x = m x) :
    (invoke s ra).mem x = m x := by
  refine (storeLE_changes x (List.forall_mem_singleton.mpr ?_)).trans same
  change 8 ≤ (x - (s.regs 4 - 8)).toNat
  rw [top, above]
  bv_omega

/-- The code of the hash functions replaces their contracts. -/
theorem Agrees.implements
    (h : Agrees p (Library.patch HashEntry (hashing p H) lib) live protect I respond m r f old fs ra
      script cap sig verdict)
    (host : HashHost p q H (r 14) lib)
    (prog : ∀ heap : Memory, (∀ x, I x → heap x = m x) → HashProgram q fs (r 14) heap)
    (forward : Forward r) (turn : Unturned respond) (above : r 4 = old + 200)
    (inputs : ∀ x, I x → live x ∧ 296 ≤ (x - old).toNat) :
    Implements p (lib.only fun s => ¬HashEntry s) live protect I respond m r f old fs ra script cap
      sig verdict := by
  -- from the call of Execute on
  have called (s : State) (top : s.regs 4 = r 4 + 8) (base : s.fsBase = fs)
      (flag : s.regs 48 = r 48) (same : ∀ x, I x → s.mem x = m x)
      (run : Wide.Leads p (Library.patch HashEntry (hashing p H) lib) (invoke s ra)
        (Judged old ra verdict)) :
      Wide.Leads p (lib.only fun s => ¬HashEntry s) (invoke s ra) (Judged old ra verdict) := by
    refine (implement run host ?_ ?_).mono fun _ => And.left
    · rw [show (invoke s ra).fsBase = fs from base]
      exact prog _ fun x mem => invoke_same top above (inputs x mem).2 (same x mem)
    · have still : (invoke s ra).regs 48 = r 48 := (by rfl : _ = s.regs 48).trans flag
      unfold Forward
      rw [still]
      exact forward
  refine h.imp ?_ (.imp_right (.imp_right (.imp_right (.imp_right ?_))))
  · rintro ⟨hash, vm, pair, main, alt, s, g, made, run⟩
    refine ⟨hash, vm, pair, main, alt, s, g, made, ?_⟩
    obtain ⟨o, -, top, -, -, base, -, -, -, -, -, -, -, -, data⟩ :
        ∃ o, BuiltWith hash p live old fs vm pair main alt r m script (word sig.length) cap s g o :=
      made.elim (fun ⟨_, _, _, _, _, _, ret⟩ => ⟨_, ret⟩)
        fun ⟨_, _, _, _, _, _, _, eq, _, _, _, _, _, _, _, _, _, _, ret, _⟩ => ⟨_, eq ▸ ret⟩
    exact called s top base (made.turned turn)
      (fun x mem => preserved_byte data.kept (inputs x mem).1 (inputs x mem).2) (.of run)
  rintro ⟨hash, vm, pair, main, alt, s, w, g, path, rest, pc, ⟨base, thread, same⟩, run⟩
  refine ⟨hash, vm, pair, main, alt, s, w, g, path, rest, pc, ?_⟩
  have flag := (rest.turned turn).trans (path.turned turn)
  refine (implement (.of run) host (base ▸ prog _ same) (by unfold Forward; rw [flag]; assumption)
    ).mono fun t ⟨⟨x, o, nonzero, back, next⟩, base', flag'⟩ => ⟨x, o, nonzero, back, ?_⟩
  exact called t back.top (base'.trans base) (flag'.trans flag) back.same (.of next)

end BtcLean.Impl.ISA.X86.NewEngine
