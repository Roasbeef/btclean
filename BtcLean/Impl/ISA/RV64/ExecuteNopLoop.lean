import BtcLean.Impl.ISA.RV64.ExecuteNopAdvance

/-!
  # The RV64 OP_NOP suffix loop

  Every iteration starts at the return from the preceding Step.
  The engine holds the original nil stack item and the cursor
  selects the next OP_NOP. A successful Step at the end of the
  script calls DropN.

  Checked claims:
  * The loop can stop at any NOP within the operation limit,
    including the last successful one in a longer script.
  * A cursor equal to the script length reaches the linked alternate
    stack drop with count zero and the opcode index advanced.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- From the first k NOPs through NOP n, both counts advance to n
and the cursor reaches n + 1. The script may contain more bytes. -/
theorem NopReady.through (req : NopReady live m old vm main ra (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24)
    (suffix : ∀ i (_lo : k < i) (hi : i < pk.length), pk[i] = 97)
    (length : n + 1 ≤ pk.length) (limit : pk.length ≤ 10000)
    (more : k < n) (bound : n ≤ 201) :
    CheckedArrives p t (NopChecked live m old vm main ra (r 27) (r 10) pk n) := by
  induction distance : n - k using Nat.strong_induction_on generalizing k t with
  | h d ih =>
    obtain ⟨u, run, checked⟩ :=
      req.check h env images ctx code dispatch table free clear frame item (by omega)
        (by omega) (suffix _ (by omega) (by omega)) (by omega)
    by_cases last : k + 1 = n
    · rw [last] at checked
      exact ⟨u, run, checked⟩
    obtain ⟨v, step, next⟩ := checked.advance h images ctx clear free (by omega) (by omega)
    obtain ⟨w, path, done⟩ :=
      ih (n - (k + 1)) (by omega) next (fun i lo hi => suffix _ (by omega) hi)
        (by omega) rfl
    exact ⟨w, run.trans (step.trans path), done⟩

/-- Every remaining NOP contributes one counted operation while
the linked loop preserves the nil operand. On the last NOP the
cursor reaches the script length and both counts equal n. -/
theorem NopReady.loop (req : NopReady live m old vm main ra (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24)
    (suffix : ∀ i (_lo : k < i) (hi : i < pk.length), pk[i] = 97)
    (length : pk.length = n + 1) (more : k < n) (bound : n ≤ 201) :
    CheckedArrives p t (NopChecked live m old vm main ra (r 27) (r 10) pk n) := by
  exact req.through h env images ctx code dispatch table free clear frame item suffix
    (by omega) (by omega) more bound

/-- The final Step advances its opcode index to n + 1 and reaches
DropN with a zero count on the empty alternate stack. -/
theorem SingletonChecked.drop {buf len capacity : Word}
    (req : SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk n t)
    (engine : Allocated p live old vm 440) (images : Images p live old m)
    (length : pk.length = n + 1) (limit : pk.length ≤ 10000) :
    CheckedArrives p t (DropAt t.mem (base old) vm (r 27) (word (n + 1))) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, receiver, data, _, idx, view, _, nil⟩ := req
  dsimp only at addr top thread receiver data idx view nil ⊢
  subst pc
  obtain ⟨_, _, _, _, alt, depth, _, kept⟩ := data
  have method := images.method.after kept
  have cursor : signed32 (readLE out (vm + 204) 4) = ↑(n + 1 : Nat) := by
    simpa [BitVec.add_assoc] using view.cursor
  obtain ⟨u, path, done⟩ := terminalDone method.1 method.2.1 (engine.apart method.2.2.1)
    engine.1.2.1 engine.2.1 engine.2.2.1 receiver idx nil
    (by rw [cursor, signedLength view limit, length]) depth alt
  rw [top, thread, show word n + 1 = word (n + 1) from BitVec.ofNat_add_ofNat n 1] at done
  exact ⟨u, path, done⟩

/-- After a nil push and the last NOP, Step increments the index
and reaches DropN on the empty alternate stack. -/
theorem NopChecked.drop
    (req : NopChecked live m old vm main ra (r 27) (r 10) pk n t)
    (engine : Allocated p live old vm 440) (images : Images p live old m)
    (length : pk.length = n + 1) (limit : pk.length ≤ 10000) :
    CheckedArrives p t (DropAt t.mem (base old) vm (r 27) (word (n + 1))) :=
  SingletonChecked.drop req engine images length limit

end BtcLean.Impl.ISA.RV64.Execute
