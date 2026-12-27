import BtcLean.Impl.ISA.X86.EngineNested
import BtcLean.Impl.ISA.X86.EngineProgramCalled
import BtcLean.Script.Spend.EcdsaScripts

/-!
  # btcd on x86-64 starts the script loop for a witness program inside P2SH

  The locking script is a P2SH script, and the P2SH and witness rules are active. The
  input script is the canonical push of a witness program, as the witness rule demands.
  The redeem script has at least 7 bytes.

  Checked claims:
  * NewEngine returns an engine that holds the P2SH mark, the version and the program.
  * Execute then starts its script loop at the input script. This script has one push
    and no signature opcode.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Arrival Called taken)
open BtcLean.Script (SignatureChecker SpendContext Token isPayToScriptHash isPushOnly pushEncoding
  witnessProgram?)

/-- What the canonical push of a witness program looks like. -/
theorem nested_shape {redeem program : List UInt8} {ver : Nat}
    (found : witnessProgram? redeem = some (ver, program)) :
    (4 ≤ redeem.length ∧ redeem.length ≤ 42) ∧
      pushEncoding redeem = UInt8.ofNat redeem.length :: redeem ∧
      Token.readAll (pushEncoding redeem) = [⟨UInt8.ofNat redeem.length, redeem⟩] ∧
      isPushOnly (pushEncoding redeem) = true := by
  have few := Program.size found
  have shape : pushEncoding redeem = UInt8.ofNat redeem.length :: redeem := by
    unfold pushEncoding
    exact ite_eq_left (by omega)
  have read := Token.read_pushEncoding (data := redeem) (by omega) []
  rw [List.append_nil] at read
  have tokens : Token.readAll (pushEncoding redeem) = [⟨UInt8.ofNat redeem.length, redeem⟩] := by
    rw [shape, Token.readAll_of_read_some read, Token.readAll]
  have only := Script.isPushOnly_pushes [redeem] (by simpa using (by omega : redeem.length ≤ 520))
  exact ⟨few, shape, tokens, by simpa using only⟩

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt c : Word}
  {i count ver : Nat} {sig pk redeem program : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {s : State} {o : Word × Word} {x : Word} {sc : Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

/-- NewEngine returns an engine that holds the witness program of the redeem script. -/
theorem EngineBase.returns_nested
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program))
    (wide : 7 ≤ redeem.length ∨ Execute.Blocks p) (active : flags.witness = true)
    (deep : RedeemStack p live respond m r f old fs)
    (more : PushCode p live m old) (arguments : FetchArguments m r old)
    (answers : PushRuntime p live respond old fs r f m (at_.script + 1) redeem.length) :
    ∃ vm pair main alt s c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      Built true p live respond old fs vm pair main alt r f m at_.script (word sig.length) at_.cap s
        (some (nestedWords at_.script c ver program.length)) := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness active
  obtain ⟨-, shape, tokens, pushes⟩ := nested_shape found
  have last : (FinalData.last sig).data = redeem := by
    rw [only, FinalData.last, tokens]
    rfl
  have length := congrArg List.length (only.trans shape)
  rw [List.length_cons] at length
  exact NewEngine.returns_nested h.setup at_ observed clean push minimal (on.trans active)
    (p2sh.trans both) h.top h.zero.1 h.zero.2 h.link.1 h.objects h.engine h.array h.free deep
    h.parser h.scanner h.unlocking h.locking h.size lock h.short.1 (only ▸ pushes)
    (scriptHash_plain lock) (last.symm ▸ found) (by rw [last]; exact only.trans shape)
    (wide.imp_left (by omega)) h.stack h.allocations code more arguments (last.symm ▸ answers)
    h.source

/-- After the return of NewEngine the caller calls Execute, and the script loop
starts at the input script. -/
theorem EngineBase.nested_called {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap} {fee need spare : Nat}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (only : sig = pushEncoding redeem) (found : witnessProgram? redeem = some (ver, program))
    (ret : Rested true I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s (some (nestedWords at_.script c ver program.length)) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (checker : SignatureChecker)
    (deep : need + 256 ≤ a.depth) (rich : sig.length * fee + spare ≤ H.room s.mem)
    (facts : extra (taken vm pair J) s.mem) :
    Called ⟨p, H, ⟨flags, .base, checker, sig⟩,
      ⟨vm, main, alt, pair, 2, 0, at_.script, at_.cap.toNat, 0, 1003⟩, extra, steady, fee, need,
        0, 0⟩
      (opening a r vm pair J spare) ra (invoke s ra) := by
  obtain ⟨few, shape, tokens, -⟩ := nested_shape found
  have some' : sig ≠ [] := by
    rw [only, shape]
    exact List.cons_ne_nil _ _
  refine h.called (k := 0) ret arrival wide checker (ite_eq_right some').symm deep rich facts
    (.inr ?_)
  change ∀ t ∈ Token.readAll sig, Bare t.opcode
  rw [only, tokens]
  rintro t (_ | ⟨_, ⟨⟩⟩)
  refine .inl ?_
  change (UInt8.ofNat redeem.length).toNat ≤ 96
  rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
  omega

end BtcLean.Impl.ISA.X86.NewEngine
