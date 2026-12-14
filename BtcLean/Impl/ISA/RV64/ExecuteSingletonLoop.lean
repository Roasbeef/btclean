import BtcLean.Impl.ISA.RV64.ExecuteNopLoop
import BtcLean.Impl.ISA.RV64.ExecuteNopOperand

/-!
  # RV64 NOP iteration with an arbitrary singleton stack

  The first push and each following NOP reach the same index update.
  When the script ends this is also where Step prepares to call DropN.

  Checked claims:
  * Zero through 201 following NOPs leave the singleton header intact
    while advancing the cursor, operation count and opcode index,
    even if more bytes follow.
  * The final index write gives exactly the iterated memory expression,
    so the payload preservation theorem applies to the reached state.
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

/-- After the first k NOPs, completing through NOP n reaches its
index update and preserves the exact memory expression. Further
script bytes may follow that NOP. -/
theorem SingletonChecked.through {buf len capacity : Word}
    (req : SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk k t)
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
    (le : k ≤ n) (bound : n ≤ 201) :
    ∃ u, CheckedTrace p t u ∧
      SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk n u ∧
      storeLE 8 u.mem (vm + 160) (word (n + 1)) =
        nopUpdates old vm k (n - k) (storeLE 8 t.mem (vm + 160) (word (k + 1))) := by
  induction distance : n - k using Nat.strong_induction_on generalizing k t with
  | h d ih =>
    by_cases done : k = n
    · subst k
      exact ⟨t, .refl, req, by rw [← distance, Nat.sub_self, nopUpdates]⟩
    have data := req.2.2.2.2.1
    have updated := data.index (returnedFrame h).engine clear (itemEngine h) (word (k + 1))
    obtain ⟨v, step, first, ready⟩ :=
      req.advance updated h images ctx clear free (by omega) (by omega)
    have run := ready.run h env images ctx code dispatch table free clear frame item (by omega)
      (by omega) (suffix _ (by omega) (by omega)) (by omega)
    obtain ⟨u, path, next, checked⟩ := ready.checked h env images ctx clear frame run
    obtain ⟨w, rest, final, memory⟩ :=
      ih (n - (k + 1)) (by omega) checked (fun _ _ hi => suffix _ (by omega) hi)
        (by omega) rfl
    refine ⟨w, step.trans (path.trans rest), final, ?_⟩
    rw [show d = (n - (k + 1)) + 1 by omega, nopUpdates, memory, next, first]

/-- From the index update after the first k NOPs, the remaining NOPs
reach the final update with count n and cursor n + 1. Including that
write gives the heap obtained by composing the individual updates. -/
theorem SingletonChecked.loop {buf len capacity : Word}
    (req : SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk k t)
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
    (length : pk.length = n + 1) (le : k ≤ n) (bound : n ≤ 201) :
    ∃ u, CheckedTrace p t u ∧
      SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk n u ∧
      storeLE 8 u.mem (vm + 160) (word (n + 1)) =
        nopUpdates old vm k (n - k) (storeLE 8 t.mem (vm + 160) (word (k + 1))) := by
  exact req.through h env images ctx code dispatch table free clear frame item suffix
    (by omega) (by omega) le bound

end BtcLean.Impl.ISA.RV64.Execute
