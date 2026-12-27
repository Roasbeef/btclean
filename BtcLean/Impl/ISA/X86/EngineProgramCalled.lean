import BtcLean.Impl.ISA.X86.EngineCalled
import BtcLean.Impl.ISA.X86.EngineProgram
import BtcLean.Script.Interpreter.Skip
import BtcLean.Script.SigOps.Templates

/-!
  # btcd on x86-64 starts the script loop on a witness program

  The locking script is a witness program, the input script is empty, and the
  P2SH and witness rules are active.

  Checked claims:
  * NewEngine returns an engine that holds the version and the program.
  * Execute then starts its script loop at the locking script. This script has
    two pushes and no signature opcode.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Arrival Called taken)
open BtcLean.Script (SignatureChecker SpendContext Token isPayToScriptHash witnessProgram?)

/-- A witness program is a version opcode and one direct push. -/
theorem program_tokens {pk program : List UInt8} {ver : Nat}
    (found : witnessProgram? pk = some (ver, program)) :
    ∃ op : UInt8, op.toNat ≤ 96 ∧ program.length ≤ 40 ∧
      Token.readAll pk = [⟨op, []⟩, ⟨UInt8.ofNat program.length, program⟩] := by
  unfold witnessProgram? at found
  split at found
  · rename_i op size rest
    split at found
    · rename_i shape
      obtain ⟨low, high, version, push⟩ := shape
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨-, rfl⟩ := found
      simp only [List.length_cons] at high push
      have count : size = UInt8.ofNat rest.length := by
        rw [← UInt8.toNat_inj, UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
        omega
      have second : Token.readAll (size :: rest) = [⟨UInt8.ofNat rest.length, rest⟩] := by
        have read := Token.read_pushEncoding (data := rest) (by omega) []
        rw [List.append_nil] at read
        rw [count, Token.readAll_of_read_some read, Token.readAll]
      refine ⟨op, ?_, by omega, ?_⟩
      · rcases version with rfl | range
        · decide
        · omega
      · have first : Token.read op (size :: rest) = some (⟨op, []⟩, size :: rest) := by
          rcases version with rfl | range
          · exact Token.read_pushEncoding (data := []) (by decide) (size :: rest)
          · exact Script.Interpreter.Token.read_of_lt (by omega) _
        rw [Token.readAll_of_read_some first, second]
    · cases found
  · cases found

/-- A witness program has no signature opcode. -/
theorem program_bare {pk program : List UInt8} {ver : Nat}
    (found : witnessProgram? pk = some (ver, program)) : ∀ t ∈ Token.readAll pk, Bare t.opcode := by
  obtain ⟨op, low, short, tokens⟩ := program_tokens found
  rw [tokens]
  rintro t (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
  · exact .inl low
  · refine .inl ?_
    change (UInt8.ofNat program.length).toNat ≤ 96
    rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
    omega

/-- A witness program is not a P2SH output. -/
theorem program_ordinary {pk program : List UInt8} {ver : Nat}
    (found : witnessProgram? pk = some (ver, program)) : isPayToScriptHash pk = false := by
  by_contra lock
  rw [Bool.not_eq_false] at lock
  unfold witnessProgram? at found
  split at found
  · rename_i op size rest
    split at found
    · rename_i shape
      simp only [isPayToScriptHash, Bool.and_eq_true, beq_iff_eq, List.getElem?_cons_zero,
        Option.some.injEq] at lock
      obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := lock
      exact absurd shape.2.2.1 (by decide)
    · cases found
  · cases found

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count room ver : Nat} {pk program : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {s : State} {o : Word × Word} {x : Word} {sc : Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}

/-- NewEngine returns an engine that holds the witness program. -/
theorem EngineBase.returns_program
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags
      ctx sc) (found : witnessProgram? pk = some (ver, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0) (arguments : FetchArguments m r old) :
    ∃ vm pair main alt s, Built false p live respond old fs vm pair main alt r f m at_.script
      (word ([] : List UInt8).length) at_.cap s (some (nativeWords r ver program.length)) := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness active
  have apart (vm pair : Word) (t : State) (via : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    obtain ⟨u, one, -⟩ := id via
    exact ⟨h.engine vm u one, h.array vm pair t via⟩
  exact NewEngine.returns_program h.setup at_ observed clean push minimal (on.trans active)
    (p2sh.trans both) (program_ordinary found) found h.top h.zero.1 h.zero.2 h.link.1 h.objects
    apart h.free h.parser h.unlocking h.locking h.size h.stack h.allocations code present arguments
    h.source

/-- After the return of NewEngine the caller calls Execute, and the script loop
starts at the locking script. -/
theorem EngineBase.program_called {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap}
    {fee need grow sign spare : Nat}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags
      ctx sc) (found : witnessProgram? pk = some (ver, program))
    (ret : Rested false I vm pair main alt r x m at_.script
      (word ([] : List UInt8).length) at_.cap s (some (nativeWords r ver program.length)) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (checker : SignatureChecker)
    (deep : need + 256 ≤ a.depth) (rich : pk.length * fee + spare ≤ H.room s.mem)
    (facts : extra (taken vm pair J) s.mem) :
    Called ⟨p, H, ⟨flags, .base, checker, pk⟩, ⟨vm, main, alt, pair, 2, 1, r 0, (r 1).toNat, 0,
      1003⟩, extra, steady, fee, need, grow, sign⟩ (opening a r vm pair J spare) ra (invoke s ra) :=
  h.called (k := 1) ret arrival wide checker rfl deep rich facts (.inr (program_bare found))

end BtcLean.Impl.ISA.X86.NewEngine
