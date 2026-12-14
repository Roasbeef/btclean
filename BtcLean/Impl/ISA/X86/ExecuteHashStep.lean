import BtcLean.Impl.ISA.X86.ExecuteHashEntry

/-!
  # A linked Step from opcode read to the x86-64 HASH160 call

  Checked claims:
  * At a live OP_HASH160 the linked Step reaches the direct call.
  * The read, count, jump and call preserve prior stack items.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

/-- The reader, charged dispatch and HASH160 call use successive
states of the same checked Step. No helper instruction runs yet. -/
def Hash160Path (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8)
    (pos cap d count : Nat) (ordinal : Word) (t v : State) : Prop :=
  ∃ u w, ReadOpcode p t (child old) vm data bytes pos cap ⟨169, []⟩
      (bytes.drop (pos + 1)) ordinal (word count) u ∧
    CheckedTrace p u w ∧
    AtCounted live m old fs vm main bp ra g data index bytes pos cap d count ordinal 169 t u w ∧
    CheckedTrace p w v ∧ Hash160Entry live m old fs vm main g d t w v

/-- At a live OP_HASH160 the checked reader consumes one byte,
Step charges one operation and the dispatcher enters the linked
hash helper with the original stack. -/
theorem PushReady.hash160 {sigLen : Word}
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) index bytes pos capacity.toNat
      d ordinal (word count) t)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d ≤ 1000)
    (deep : DupFrame p live old vm main 1003)
    (op : bytes[pos]'ready.remaining.1 = 169) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ v, Hash160Path p live m old fs vm main (r 5) ra (r 14) (r 0) index bytes
      pos capacity.toNat d count ordinal t v := by
  obtain ⟨parsed, u, path, _, w, run, entry⟩ :=
    ready.enterCounted h env images image ctx code free clear outside bound charge depth
      op (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, v, trace, call⟩ := entry.hash160 code deep depth
  exact ⟨parsed, v, u, w, path, run, entry, trace, call⟩

variable {v : State}

/-- From the Step entry to the pushed dispatcher continuation every
instruction has passed the architectural checks. -/
theorem Hash160Path.trace
    (run : Hash160Path p live m old fs vm main bp ra g data index bytes pos cap d count
      ordinal t v) : CheckedTrace p t v := by
  obtain ⟨_, _, read, jump, _, call, _⟩ := run
  exact (read.trace.trans jump).trans call

/-- Every prior slot retains the original payload through this call. -/
theorem Hash160Path.item {source sourceCap : Word} {j : Nat}
    (run : Hash160Path p live m old fs vm main bp ra g data index bytes pos cap d count
      ordinal t v)
    (item : PushItem p t.mem main source sig.length start sourceCap.toNat j token)
    (src : ParseInput p live m old g source sourceCap sig)
    (before : Preserved live old 296 m t.mem) (bound : j < d) :
    PushItem p v.mem main source sig.length start sourceCap.toNat j token := by
  obtain ⟨_, _, _, _, _, _, call⟩ := run
  exact call.item item src before bound

end BtcLean.Impl.ISA.X86.Execute
