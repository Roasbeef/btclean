import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Setting
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given

/-!
# The fields of the manager that `ConnectBlock` reads

`Chainstate` has a reference to the `ChainstateManager`. `ConnectBlock` reads the parameters of the
network, the hash of the block up to which the scripts are assumed to be valid, and the list of the
worker threads for scripts. The first version of the proof has two conditions: there is no assumed
valid block, and there are no worker threads (`-assumevalid=0 -par=1`).

Checked claims:

* `ManagerAt.frozen`: the fields survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {a c : Word} {m heap : Memory}

/-- The manager at `a`. Its parameters are at `c`. -/
structure ManagerAt (p : Permissions) (a c : Word) (m : Memory) : Prop where
  /-- The pointer to the parameters. -/
  chain : Given p 8 (a + 1832#64, 8)
  /-- Its value. -/
  params : readLE m (a + 1832#64) 8 = c
  /-- The list of the worker threads. -/
  threads : Given p 8 (a + 1624#64, 16)
  /-- It is empty. -/
  alone : readLE m (a + 1632#64) 8 = readLE m (a + 1624#64) 8
  /-- The optional hash of the assumed valid block. -/
  assumed : Given p 1 (a + 1928#64, 33)
  /-- The option has a value. -/
  set : readLE m (a + 1960#64) 1 = 1#64
  /-- The value is the null hash. -/
  none : Zeros m (a + 1928#64) 32

/-- The fields survive changes of writable bytes. -/
theorem ManagerAt.frozen (h : ManagerAt p a c m) (same : Frozen p m heap) :
    ManagerAt p a c heap := by
  obtain ⟨chain, params, threads, alone, assumed, set, none⟩ := h
  have one := fixed_copy same chain.2
  have two := fixed_copy same threads.2
  have three := fixed_copy same assumed.2
  refine ⟨chain, by rv_fact, threads, by rv_fact, assumed, by rv_fact, fun i lt => ?_⟩
  exact (three i (by omega)).trans (none i lt)

end BtcLean.Impl.ISA.RV64.Chain
